#!/usr/bin/env python3
"""
Erdos Problem #195 — Living Knowledge Graph Engine (kg.py)

Zero-dependency Python 3 CLI + SQLite FTS5 & graph index engine for the
Obsidian-compatible Markdown knowledge graph under 195/kg/.

Commands:
  index      Parse nodes/**/*.md, build .kg_index.sqlite, graph.json, MOC.md
  query      Full-text FTS5 ranked search with metadata filters
  show       Display a node's full metadata, body, and incoming/outgoing edges
  neighbors  BFS neighborhood exploration around a node
  path       Shortest directed and undirected paths between two nodes
  bridges    List cross-domain bridges and compute structural holes
  gaps       Report open hypotheses, untested bridges, unproven lemmas, dead-ends
  add-node   Atomically create a new node Markdown file + incremental re-index
  add-edge   Atomically append a typed edge to a node's YAML frontmatter + re-index
  validate   Strict schema, uniqueness, dangling-link, and orphan checks
  stats      Compact text/JSON summary of graph metrics
"""

from __future__ import annotations

import argparse
import collections
import contextlib
import dataclasses
import datetime
import json
import os
import re
import sqlite3
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

# Ensure UTF-8 console output on Windows PowerShell 5.1 without UnicodeEncodeError
for _stream_name in ("stdout", "stderr"):
    _stream = getattr(sys, _stream_name, None)
    if _stream is not None and hasattr(_stream, "reconfigure"):
        try:
            _stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass

# ---------------------------------------------------------------------------
# Controlled Vocabularies & Schema Constants
# ---------------------------------------------------------------------------

SCHEMA_VERSION = "1.0"

VALID_TYPES: Tuple[str, ...] = (
    "problem",
    "theorem",
    "lemma",
    "conjecture",
    "construction",
    "obstruction",
    "paper",
    "concept",
    "bridge",
    "experiment",
    "hypothesis",
    "dead-end",
    "lean-module",
)

VALID_DOMAINS: Tuple[str, ...] = (
    "additive-combinatorics",
    "order-theory",
    "dynamics",
    "p-adic",
    "geometry",
    "spectral-fourier",
    "automata-logic",
    "game-theory",
    "topology",
    "probability",
    "computation",
    "lean",
)

VALID_STATUSES: Tuple[str, ...] = (
    "open",
    "proven",
    "formalized",
    "conjectured",
    "experimental",
    "refuted",
)

VALID_CONFIDENCES: Tuple[str, ...] = (
    "high",
    "medium",
    "low",
    "speculative",
)

VALID_RELS: Tuple[str, ...] = (
    "depends_on",
    "implies",
    "reformulates",
    "contradicts",
    "analogous_to",
    "bridges",
    "obstructs",
    "witnesses",
    "formalizes",
    "tests",
    "inspired_by",
)

BRIDGE_RELS: Set[str] = {"bridges", "analogous_to"}

REQUIRED_FIELDS: Tuple[str, ...] = (
    "id",
    "title",
    "type",
    "domain",
    "status",
    "confidence",
    "author",
    "created",
)

SLUG_RE = re.compile(r"^[a-z0-9][a-z0-9-]*$")
DATE_RE = re.compile(r"^\d{4}-\d{2}-\d{2}$")
WIKILINK_RE = re.compile(r"\[\[([^\]|#]+)(?:#[^\]|]*)?(?:\|[^\]]*)?\]\]")


# ---------------------------------------------------------------------------
# Data Structures
# ---------------------------------------------------------------------------

@dataclasses.dataclass
class Edge:
    to: str
    rel: str
    note: str = ""


@dataclasses.dataclass
class Node:
    id: str
    title: str
    type: str
    domain: str
    status: str
    confidence: str
    author: str
    created: str
    sources: List[str]
    tags: List[str]
    edges: List[Edge]
    wikilinks: List[str]
    body: str
    rel_path: str
    abs_path: Path
    raw_frontmatter: Dict[str, Any] = dataclasses.field(default_factory=dict)


class FrontmatterError(ValueError):
    """Raised when a Markdown file has missing or malformed YAML frontmatter."""


# ---------------------------------------------------------------------------
# Cross-Process File Lock & Atomic I/O (Windows + POSIX)
# ---------------------------------------------------------------------------

@contextlib.contextmanager
def kg_lock(root: Path, timeout: float = 15.0):
    """Advisory cross-process lock using OS primitives (msvcrt / fcntl)."""
    lock_path = root / ".kg.lock"
    root.mkdir(parents=True, exist_ok=True)
    fh = open(lock_path, "a+b")
    try:
        fh.seek(0)
        if os.fstat(fh.fileno()).st_size == 0:
            fh.write(b"0")
            fh.flush()
        deadline = time.monotonic() + timeout
        acquired = False
        while True:
            try:
                if os.name == "nt":
                    import msvcrt

                    fh.seek(0)
                    msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)
                else:
                    import fcntl

                    fcntl.flock(fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                acquired = True
                break
            except OSError:
                if time.monotonic() >= deadline:
                    raise TimeoutError(f"Timed out waiting for KG lock: {lock_path}")
                time.sleep(0.05)
        try:
            yield
        finally:
            if acquired:
                try:
                    if os.name == "nt":
                        import msvcrt

                        fh.seek(0)
                        msvcrt.locking(fh.fileno(), msvcrt.LK_UNLCK, 1)
                    else:
                        import fcntl

                        fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
                except OSError:
                    pass
    finally:
        fh.close()


def atomic_write_text(path: Path, content: str) -> None:
    """Write UTF-8 text atomically using temp file in same directory + os.replace."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(content)
            fh.flush()
            os.fsync(fh.fileno())
        last_err: Optional[OSError] = None
        for _ in range(10):
            try:
                os.replace(tmp_path, path)
                return
            except PermissionError as exc:
                last_err = exc
                time.sleep(0.03)
        if last_err is not None:
            raise last_err
    except Exception:
        try:
            if tmp_path.exists():
                tmp_path.unlink()
        except OSError:
            pass
        raise


# ---------------------------------------------------------------------------
# Lightweight Zero-Dependency YAML Frontmatter Parser & Serializer
# ---------------------------------------------------------------------------

def _strip_inline_comment(text: str) -> str:
    """Strip `# comment` outside quotes, only when `#` starts line or follows whitespace."""
    in_single = False
    in_double = False
    escaped = False
    for idx, ch in enumerate(text):
        if in_double:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_double = False
        elif in_single:
            if ch == "'":
                # YAML single-quote escape is ''
                if idx + 1 < len(text) and text[idx + 1] == "'":
                    continue
                in_single = False
        else:
            if ch == '"':
                in_double = True
            elif ch == "'":
                in_single = True
            elif ch == "#" and (idx == 0 or text[idx - 1].isspace()):
                return text[:idx].rstrip()
    return text.rstrip()


def _parse_scalar(raw: str) -> str:
    """Parse a YAML scalar (double-quoted, single-quoted, or unquoted) to string."""
    s = _strip_inline_comment(raw).strip()
    if not s:
        return ""
    if len(s) >= 2 and s[0] == '"' and s[-1] == '"':
        inner = s[1:-1]
        out: List[str] = []
        i = 0
        n = len(inner)
        while i < n:
            ch = inner[i]
            if ch == "\\" and i + 1 < n:
                nxt = inner[i + 1]
                if nxt == '"':
                    out.append('"')
                elif nxt == "\\":
                    out.append("\\")
                elif nxt == "n":
                    out.append("\n")
                elif nxt == "t":
                    out.append("\t")
                elif nxt == "r":
                    out.append("\r")
                else:
                    out.append("\\" + nxt)
                i += 2
            else:
                out.append(ch)
                i += 1
        return "".join(out)
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        return s[1:-1].replace("''", "'")
    return s


def _split_flow_items(inner: str) -> List[str]:
    """Split comma-separated YAML flow elements respecting quotes and nested brackets."""
    items: List[str] = []
    buf: List[str] = []
    in_single = False
    in_double = False
    escaped = False
    depth = 0
    for idx, ch in enumerate(inner):
        if in_double:
            buf.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_double = False
        elif in_single:
            buf.append(ch)
            if ch == "'":
                if idx + 1 < len(inner) and inner[idx + 1] == "'":
                    continue
                in_single = False
        else:
            if ch == '"':
                in_double = True
                buf.append(ch)
            elif ch == "'":
                in_single = True
                buf.append(ch)
            elif ch in "[{":
                depth += 1
                buf.append(ch)
            elif ch in "]}":
                depth = max(0, depth - 1)
                buf.append(ch)
            elif ch == "," and depth == 0:
                piece = "".join(buf).strip()
                if piece:
                    items.append(piece)
                buf = []
            else:
                buf.append(ch)
    tail = "".join(buf).strip()
    if tail:
        items.append(tail)
    return items


def _find_key_colon(line: str) -> int:
    """Find index of key-value separator `:` outside quotes (must be followed by space or EOL)."""
    in_single = False
    in_double = False
    escaped = False
    for idx, ch in enumerate(line):
        if in_double:
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_double = False
        elif in_single:
            if ch == "'":
                in_single = False
        else:
            if ch == '"':
                in_double = True
            elif ch == "'":
                in_single = True
            elif ch == ":":
                if idx + 1 == len(line) or line[idx + 1].isspace():
                    return idx
    return -1


def _parse_flow_dict(text: str) -> Dict[str, Any]:
    s = _strip_inline_comment(text).strip()
    if not (s.startswith("{") and s.endswith("}")):
        raise FrontmatterError(f"Malformed inline mapping: {text!r}")
    inner = s[1:-1].strip()
    if not inner:
        return {}
    result: Dict[str, Any] = {}
    for item in _split_flow_items(inner):
        cidx = _find_key_colon(item)
        if cidx < 0:
            raise FrontmatterError(f"Malformed key:value in inline mapping: {item!r}")
        k = _parse_scalar(item[:cidx])
        v = _parse_inline_value(item[cidx + 1 :].strip())
        result[k] = v
    return result


def _parse_inline_value(raw: str) -> Any:
    s = _strip_inline_comment(raw).strip()
    if not s:
        return ""
    if s.startswith("[") and s.endswith("]"):
        inner = s[1:-1].strip()
        if not inner:
            return []
        return [_parse_inline_value(part) for part in _split_flow_items(inner)]
    if s.startswith("{") and s.endswith("}"):
        return _parse_flow_dict(s)
    return _parse_scalar(s)


def _indent_of(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


def parse_yaml_frontmatter(yaml_text: str) -> Dict[str, Any]:
    """
    Parse the subset of YAML used in KG frontmatter:
    - Top-level key: scalar (quoted or unquoted)
    - Top-level key: [a, b, c] inline lists
    - Top-level key: block lists of scalars (`- item`)
    - Top-level key: block lists of dicts (`- to: ...\n  rel: ...\n  note: ...`)
    - Top-level key: inline flow dicts inside lists (`- {to: ..., rel: ..., note: ...}`)
    - Block scalars (`|`, `>`, `|-`, `>-`)
    """
    lines = yaml_text.splitlines()
    data: Dict[str, Any] = {}
    i = 0
    n = len(lines)

    while i < n:
        raw_line = lines[i]
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            i += 1
            continue

        if _indent_of(raw_line) != 0:
            raise FrontmatterError(
                f"Unexpected indentation on frontmatter line {i + 1}: {raw_line!r}"
            )

        cidx = _find_key_colon(raw_line)
        if cidx < 0:
            raise FrontmatterError(
                f"Expected 'key: value' on frontmatter line {i + 1}: {raw_line!r}"
            )

        key = _parse_scalar(raw_line[:cidx])
        if not key:
            raise FrontmatterError(f"Empty key on frontmatter line {i + 1}")
        rest = raw_line[cidx + 1 :].strip()

        # Case 1: Block scalar (| or >)
        if rest in ("|", "|-", "|+", ">", ">-", ">+"):
            fold = rest.startswith(">")
            block_lines: List[str] = []
            i += 1
            base_indent: Optional[int] = None
            while i < n:
                ln = lines[i]
                if not ln.strip():
                    block_lines.append("")
                    i += 1
                    continue
                ind = _indent_of(ln)
                if ind == 0:
                    break
                if base_indent is None:
                    base_indent = ind
                block_lines.append(ln[min(ind, base_indent) :])
                i += 1
            if fold:
                val = " ".join(part.strip() for part in block_lines).strip()
            else:
                val = "\n".join(block_lines).rstrip("\n")
            data[key] = val
            continue

        # Case 2: Inline value on same line
        if rest and not rest.startswith("#"):
            data[key] = _parse_inline_value(rest)
            i += 1
            continue

        # Case 3: Empty after colon -> look ahead for block list or block dict
        i += 1
        # Peek ahead past blank/comment lines
        peek = i
        while peek < n and (not lines[peek].strip() or lines[peek].strip().startswith("#")):
            peek += 1
        if peek >= n or _indent_of(lines[peek]) == 0:
            # Could be a top-level list at indent 0? e.g. `- item` immediately under `sources:`
            if peek < n and lines[peek].lstrip().startswith("- "):
                pass
            else:
                data[key] = [] if key in ("sources", "tags", "edges") else ""
                continue

        i = peek
        first_stripped = lines[i].lstrip()
        first_indent = _indent_of(lines[i])

        # Block list
        if first_stripped == "-" or first_stripped.startswith("- "):
            items: List[Any] = []
            list_indent = first_indent
            while i < n:
                ln = lines[i]
                st = ln.strip()
                if not st or st.startswith("#"):
                    i += 1
                    continue
                ind = _indent_of(ln)
                if ind < list_indent:
                    break
                if ind == list_indent and (st == "-" or st.startswith("- ")):
                    after_dash = st[1:].strip() if st.startswith("-") else ""
                    if not after_dash:
                        # Dict or scalar on subsequent indented lines
                        i += 1
                        item_dict: Dict[str, Any] = {}
                        while i < n:
                            sub = lines[i]
                            sub_st = sub.strip()
                            if not sub_st or sub_st.startswith("#"):
                                i += 1
                                continue
                            sub_ind = _indent_of(sub)
                            if sub_ind <= list_indent:
                                break
                            sc = _find_key_colon(sub_st)
                            if sc >= 0:
                                sk = _parse_scalar(sub_st[:sc])
                                sv = _parse_inline_value(sub_st[sc + 1 :].strip())
                                item_dict[sk] = sv
                            i += 1
                        items.append(item_dict)
                    elif after_dash.startswith("{") and after_dash.endswith("}"):
                        items.append(_parse_flow_dict(after_dash))
                        i += 1
                    else:
                        # Check whether `after_dash` is `k: v` (dict item) vs scalar item (like URL)
                        # Careful: URLs contain `http://` where `:` is NOT followed by whitespace!
                        sc = _find_key_colon(after_dash)
                        if sc >= 0 and not after_dash.startswith(("'", '"')):
                            item_dict = {}
                            sk = _parse_scalar(after_dash[:sc])
                            sv_raw = after_dash[sc + 1 :].strip()
                            item_dict[sk] = _parse_inline_value(sv_raw)
                            i += 1
                            # Read remaining fields of this dict item
                            while i < n:
                                sub = lines[i]
                                sub_st = sub.strip()
                                if not sub_st or sub_st.startswith("#"):
                                    i += 1
                                    continue
                                sub_ind = _indent_of(sub)
                                if sub_ind <= list_indent:
                                    break
                                if sub_ind == list_indent and sub_st.startswith("-"):
                                    break
                                sub_c = _find_key_colon(sub_st)
                                if sub_c >= 0:
                                    k2 = _parse_scalar(sub_st[:sub_c])
                                    v2 = _parse_inline_value(sub_st[sub_c + 1 :].strip())
                                    item_dict[k2] = v2
                                else:
                                    # Continuation line for previous dict key
                                    last_k = list(item_dict.keys())[-1]
                                    prev_v = str(item_dict[last_k])
                                    item_dict[last_k] = (
                                        (prev_v + " " + _parse_scalar(sub_st)).strip()
                                    )
                                i += 1
                            items.append(item_dict)
                        else:
                            items.append(_parse_inline_value(after_dash))
                            i += 1
                else:
                    break
            data[key] = items
        else:
            # Nested mapping under top-level key
            mapping: Dict[str, Any] = {}
            map_indent = first_indent
            while i < n:
                ln = lines[i]
                st = ln.strip()
                if not st or st.startswith("#"):
                    i += 1
                    continue
                ind = _indent_of(ln)
                if ind < map_indent:
                    break
                sc = _find_key_colon(st)
                if sc < 0:
                    raise FrontmatterError(
                        f"Expected 'key: value' inside mapping '{key}' at line {i + 1}: {ln!r}"
                    )
                sk = _parse_scalar(st[:sc])
                sv = _parse_inline_value(st[sc + 1 :].strip())
                mapping[sk] = sv
                i += 1
            data[key] = mapping

    return data


def split_frontmatter(text: str) -> Tuple[str, str]:
    """Split a Markdown document into (yaml_frontmatter_text, body_text)."""
    if text.startswith("\ufeff"):
        text = text[1:]
    lines = text.splitlines()
    idx = 0
    while idx < len(lines) and not lines[idx].strip():
        idx += 1
    if idx >= len(lines) or lines[idx].strip() != "---":
        raise FrontmatterError("Missing opening '---' YAML frontmatter delimiter")
    end_idx = -1
    for j in range(idx + 1, len(lines)):
        if lines[j].strip() in ("---", "..."):
            end_idx = j
            break
    if end_idx < 0:
        raise FrontmatterError("Missing closing '---' YAML frontmatter delimiter")
    fm_text = "\n".join(lines[idx + 1 : end_idx])
    body_text = "\n".join(lines[end_idx + 1 :]).lstrip("\n")
    return fm_text, body_text


def yaml_quote(text: str) -> str:
    """Safely double-quote a string for YAML serialization."""
    escaped = (
        text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\r\n", "\\n")
        .replace("\n", "\\n")
        .replace("\r", "\\r")
        .replace("\t", "\\t")
    )
    return f'"{escaped}"'


def serialize_node_markdown(
    *,
    node_id: str,
    title: str,
    node_type: str,
    domain: str,
    status: str,
    confidence: str,
    author: str,
    created: str,
    sources: Sequence[str],
    tags: Sequence[str],
    edges: Sequence[Edge],
    body: str,
) -> str:
    """Render a complete Markdown node file matching SCHEMA.md."""
    lines: List[str] = [
        "---",
        f"id: {node_id}",
        f"title: {yaml_quote(title)}",
        f"type: {node_type}",
        f"domain: {domain}",
        f"status: {status}",
        f"confidence: {confidence}",
        f"author: {author}",
        f"created: {created}",
    ]
    if sources:
        lines.append("sources:")
        for src in sources:
            lines.append(f"  - {yaml_quote(src)}")
    else:
        lines.append("sources: []")

    if tags:
        formatted_tags = ", ".join(
            yaml_quote(t) if any(ch in t for ch in ':,#[]{} "\'') else t for t in tags
        )
        lines.append(f"tags: [{formatted_tags}]")
    else:
        lines.append("tags: []")

    if edges:
        lines.append("edges:")
        for e in edges:
            lines.append(f"  - to: {e.to}")
            lines.append(f"    rel: {e.rel}")
            lines.append(f"    note: {yaml_quote(e.note)}")
    else:
        lines.append("edges: []")

    lines.append("---")
    lines.append("")
    body_clean = body.rstrip() + "\n" if body.strip() else ""
    return "\n".join(lines) + body_clean


def append_edge_to_markdown(text: str, edge: Edge) -> str:
    """
    Safely append an edge entry into the YAML frontmatter of an existing Markdown
    file while preserving all other frontmatter fields, comments, and the body.
    """
    bom = "\ufeff" if text.startswith("\ufeff") else ""
    raw = text[1:] if bom else text
    lines = raw.splitlines()
    start = 0
    while start < len(lines) and not lines[start].strip():
        start += 1
    if start >= len(lines) or lines[start].strip() != "---":
        raise FrontmatterError("Missing opening '---' YAML frontmatter delimiter")
    end = -1
    for j in range(start + 1, len(lines)):
        if lines[j].strip() in ("---", "..."):
            end = j
            break
    if end < 0:
        raise FrontmatterError("Missing closing '---' YAML frontmatter delimiter")

    fm_lines = lines[start + 1 : end]
    edge_block = [
        f"  - to: {edge.to}",
        f"    rel: {edge.rel}",
        f"    note: {yaml_quote(edge.note)}",
    ]

    # Locate existing top-level `edges:` key
    edges_idx = -1
    for idx, ln in enumerate(fm_lines):
        if _indent_of(ln) == 0 and re.match(r"^edges\s*:", ln):
            edges_idx = idx
            break

    if edges_idx < 0:
        # No edges key yet — add at end of frontmatter
        fm_lines.append("edges:")
        fm_lines.extend(edge_block)
    else:
        cidx = fm_lines[edges_idx].index(":")
        rest = _strip_inline_comment(fm_lines[edges_idx][cidx + 1 :]).strip()
        if rest == "[]":
            fm_lines[edges_idx] = "edges:"
            fm_lines[edges_idx + 1 : edges_idx + 1] = edge_block
        elif rest:
            # Inline list like `edges: [{...}]` -> convert cleanly? Parse and re-emit block
            parsed_existing = _parse_inline_value(rest)
            rebuilt: List[str] = ["edges:"]
            if isinstance(parsed_existing, list):
                for item in parsed_existing:
                    if isinstance(item, dict):
                        rebuilt.append(f"  - to: {item.get('to', '')}")
                        rebuilt.append(f"    rel: {item.get('rel', '')}")
                        rebuilt.append(f"    note: {yaml_quote(str(item.get('note', '')))}")
            rebuilt.extend(edge_block)
            fm_lines[edges_idx : edges_idx + 1] = rebuilt
        else:
            # Block list: find end of edges block (next top-level non-comment non-list key)
            insert_at = edges_idx + 1
            while insert_at < len(fm_lines):
                ln = fm_lines[insert_at]
                st = ln.strip()
                if not st or st.startswith("#"):
                    insert_at += 1
                    continue
                if _indent_of(ln) == 0 and not st.startswith("-"):
                    break
                insert_at += 1
            # Back up over trailing blank lines inside frontmatter
            while insert_at > edges_idx + 1 and not fm_lines[insert_at - 1].strip():
                insert_at -= 1
            fm_lines[insert_at:insert_at] = edge_block

    rebuilt_lines = lines[: start + 1] + fm_lines + lines[end:]
    return bom + "\n".join(rebuilt_lines) + "\n"


# ---------------------------------------------------------------------------
# Node Loading & Validation
# ---------------------------------------------------------------------------

def extract_wikilinks(body: str) -> List[str]:
    """Extract unique [[wikilink]] targets from Markdown body (preserving order)."""
    seen: Set[str] = set()
    out: List[str] = []
    for match in WIKILINK_RE.finditer(body):
        target = match.group(1).strip()
        if target and target not in seen:
            seen.add(target)
            out.append(target)
    return out


def parse_node_file(path: Path, nodes_dir: Path) -> Tuple[Optional[Node], List[str]]:
    """
    Parse a single Markdown node file.
    Returns (Node | None, list_of_schema_errors).
    """
    errors: List[str] = []
    rel_path = path.relative_to(nodes_dir).as_posix()
    try:
        raw_text = path.read_text(encoding="utf-8")
    except Exception as exc:
        return None, [f"{rel_path}: failed to read file: {exc}"]

    try:
        fm_text, body = split_frontmatter(raw_text)
        fm = parse_yaml_frontmatter(fm_text)
    except FrontmatterError as exc:
        return None, [f"{rel_path}: {exc}"]

    # Validate required fields
    for field in REQUIRED_FIELDS:
        val = fm.get(field)
        if val is None or (isinstance(val, str) and not val.strip()):
            errors.append(f"{rel_path}: missing required field '{field}'")

    node_id = str(fm.get("id", "")).strip()
    if node_id:
        if not SLUG_RE.match(node_id):
            errors.append(
                f"{rel_path}: invalid id '{node_id}' (must match ^[a-z0-9][a-z0-9-]*$)"
            )
        if path.stem != node_id:
            errors.append(
                f"{rel_path}: filename stem '{path.stem}' does not match frontmatter id '{node_id}'"
            )

    title = str(fm.get("title", "")).strip()
    node_type = str(fm.get("type", "")).strip()
    domain = str(fm.get("domain", "")).strip()
    status = str(fm.get("status", "")).strip()
    confidence = str(fm.get("confidence", "")).strip()
    author = str(fm.get("author", "")).strip()
    created = str(fm.get("created", "")).strip()

    if node_type and node_type not in VALID_TYPES:
        errors.append(f"{rel_path}: invalid type '{node_type}' (valid: {', '.join(VALID_TYPES)})")
    if domain and domain not in VALID_DOMAINS:
        errors.append(f"{rel_path}: invalid domain '{domain}' (valid: {', '.join(VALID_DOMAINS)})")
    if status and status not in VALID_STATUSES:
        errors.append(f"{rel_path}: invalid status '{status}' (valid: {', '.join(VALID_STATUSES)})")
    if confidence and confidence not in VALID_CONFIDENCES:
        errors.append(
            f"{rel_path}: invalid confidence '{confidence}' (valid: {', '.join(VALID_CONFIDENCES)})"
        )
    if created and not DATE_RE.match(created):
        errors.append(f"{rel_path}: invalid created date '{created}' (expected YYYY-MM-DD)")

    raw_sources = fm.get("sources", [])
    if raw_sources == "":
        raw_sources = []
    if not isinstance(raw_sources, list):
        errors.append(f"{rel_path}: 'sources' must be a list")
        sources: List[str] = []
    else:
        sources = [str(s).strip() for s in raw_sources if str(s).strip()]

    raw_tags = fm.get("tags", [])
    if raw_tags == "":
        raw_tags = []
    if not isinstance(raw_tags, list):
        errors.append(f"{rel_path}: 'tags' must be a list")
        tags: List[str] = []
    else:
        tags = [str(t).strip() for t in raw_tags if str(t).strip()]

    raw_edges = fm.get("edges", [])
    if raw_edges == "":
        raw_edges = []
    edges: List[Edge] = []
    if not isinstance(raw_edges, list):
        errors.append(f"{rel_path}: 'edges' must be a list of {{to, rel, note}} objects")
    else:
        for idx, item in enumerate(raw_edges):
            if not isinstance(item, dict):
                errors.append(f"{rel_path}: edges[{idx}] must be an object with to/rel/note")
                continue
            to_id = str(item.get("to", "")).strip()
            rel = str(item.get("rel", "")).strip()
            note = str(item.get("note", "")).strip()
            if not to_id:
                errors.append(f"{rel_path}: edges[{idx}] missing 'to'")
            elif not SLUG_RE.match(to_id):
                errors.append(f"{rel_path}: edges[{idx}] invalid target id '{to_id}'")
            if not rel:
                errors.append(f"{rel_path}: edges[{idx}] missing 'rel'")
            elif rel not in VALID_RELS:
                errors.append(
                    f"{rel_path}: edges[{idx}] invalid rel '{rel}' (valid: {', '.join(VALID_RELS)})"
                )
            if to_id and rel:
                edges.append(Edge(to=to_id, rel=rel, note=note))

    wikilinks = extract_wikilinks(body)
    node = Node(
        id=node_id or path.stem,
        title=title,
        type=node_type,
        domain=domain,
        status=status,
        confidence=confidence,
        author=author,
        created=created,
        sources=sources,
        tags=tags,
        edges=edges,
        wikilinks=wikilinks,
        body=body,
        rel_path=rel_path,
        abs_path=path,
        raw_frontmatter=fm,
    )
    return node, errors


def discover_node_files(nodes_dir: Path) -> List[Path]:
    if not nodes_dir.exists():
        return []
    return sorted(
        p for p in nodes_dir.rglob("*.md") if p.is_file() and not p.name.startswith(".")
    )


def load_all_nodes(nodes_dir: Path) -> Tuple[List[Node], List[str]]:
    """Load all node Markdown files from disk, checking duplicate IDs."""
    files = discover_node_files(nodes_dir)
    nodes: List[Node] = []
    errors: List[str] = []
    seen_ids: Dict[str, str] = {}

    for path in files:
        node, file_errors = parse_node_file(path, nodes_dir)
        errors.extend(file_errors)
        if node is None:
            continue
        if node.id in seen_ids:
            errors.append(
                f"{node.rel_path}: duplicate node id '{node.id}' (already defined in {seen_ids[node.id]})"
            )
            continue
        seen_ids[node.id] = node.rel_path
        nodes.append(node)

    nodes.sort(key=lambda nd: nd.id)
    return nodes, errors


# ---------------------------------------------------------------------------
# SQLite FTS5 & Graph Index Engine
# ---------------------------------------------------------------------------

def _sqlite_supports_fts5(conn: sqlite3.Connection) -> bool:
    try:
        conn.execute("CREATE VIRTUAL TABLE IF NOT EXISTS _fts5_probe USING fts5(x)")
        conn.execute("DROP TABLE IF EXISTS _fts5_probe")
        return True
    except sqlite3.OperationalError:
        return False


def _connect_db(db_path: Path) -> sqlite3.Connection:
    conn = sqlite3.connect(str(db_path), timeout=30.0)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = OFF")
    return conn


def _init_schema(conn: sqlite3.Connection) -> bool:
    fts5_ok = _sqlite_supports_fts5(conn)
    conn.executescript(
        """
        CREATE TABLE IF NOT EXISTS meta (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        );

        CREATE TABLE IF NOT EXISTS nodes (
            id TEXT PRIMARY KEY,
            title TEXT NOT NULL,
            type TEXT NOT NULL,
            domain TEXT NOT NULL,
            status TEXT NOT NULL,
            confidence TEXT NOT NULL,
            author TEXT NOT NULL,
            created TEXT NOT NULL,
            rel_path TEXT NOT NULL,
            sources_json TEXT NOT NULL,
            tags_json TEXT NOT NULL,
            wikilinks_json TEXT NOT NULL,
            body TEXT NOT NULL,
            out_degree INTEGER NOT NULL DEFAULT 0,
            in_degree INTEGER NOT NULL DEFAULT 0
        );

        CREATE TABLE IF NOT EXISTS edges (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            src TEXT NOT NULL,
            dst TEXT NOT NULL,
            rel TEXT NOT NULL,
            note TEXT NOT NULL,
            cross_domain INTEGER NOT NULL DEFAULT 0
        );

        CREATE INDEX IF NOT EXISTS idx_edges_src ON edges(src);
        CREATE INDEX IF NOT EXISTS idx_edges_dst ON edges(dst);
        CREATE INDEX IF NOT EXISTS idx_edges_rel ON edges(rel);
        CREATE INDEX IF NOT EXISTS idx_nodes_type ON nodes(type);
        CREATE INDEX IF NOT EXISTS idx_nodes_domain ON nodes(domain);
        CREATE INDEX IF NOT EXISTS idx_nodes_status ON nodes(status);
        """
    )
    conn.execute("DROP TABLE IF EXISTS nodes_fts")
    if fts5_ok:
        conn.execute(
            """
            CREATE VIRTUAL TABLE nodes_fts USING fts5(
                id UNINDEXED,
                title,
                tags,
                body,
                domain,
                type,
                tokenize='porter unicode61'
            )
            """
        )
    else:
        conn.execute(
            """
            CREATE TABLE nodes_fts (
                id TEXT PRIMARY KEY,
                title TEXT NOT NULL,
                tags TEXT NOT NULL,
                body TEXT NOT NULL,
                domain TEXT NOT NULL,
                type TEXT NOT NULL
            )
            """
        )
    return fts5_ok


def _recompute_degrees_and_cross_domain(conn: sqlite3.Connection) -> None:
    conn.execute("UPDATE nodes SET out_degree = 0, in_degree = 0")
    conn.execute(
        """
        UPDATE nodes
        SET out_degree = (SELECT COUNT(*) FROM edges WHERE edges.src = nodes.id),
            in_degree  = (SELECT COUNT(*) FROM edges WHERE edges.dst = nodes.id)
        """
    )
    conn.execute(
        """
        UPDATE edges
        SET cross_domain = CASE
            WHEN rel IN ('bridges', 'analogous_to') THEN 1
            WHEN EXISTS (
                SELECT 1
                FROM nodes s, nodes d
                WHERE s.id = edges.src AND d.id = edges.dst AND s.domain != d.domain
            ) THEN 1
            ELSE 0
        END
        """
    )


def _export_artifacts_from_db(root: Path, conn: sqlite3.Connection) -> Dict[str, Any]:
    """Generate deterministic graph.json and Obsidian MOC.md from SQLite state."""
    node_rows = conn.execute(
        """
        SELECT id, title, type, domain, status, confidence, author, created,
               rel_path, sources_json, tags_json, wikilinks_json, out_degree, in_degree
        FROM nodes
        ORDER BY id ASC
        """
    ).fetchall()
    edge_rows = conn.execute(
        """
        SELECT src, dst, rel, note, cross_domain
        FROM edges
        ORDER BY src ASC, dst ASC, rel ASC, id ASC
        """
    ).fetchall()

    node_map = {r["id"]: r for r in node_rows}
    by_type = collections.Counter(r["type"] for r in node_rows)
    by_domain = collections.Counter(r["domain"] for r in node_rows)
    by_status = collections.Counter(r["status"] for r in node_rows)
    by_rel = collections.Counter(e["rel"] for e in edge_rows)

    resolved_edges = [e for e in edge_rows if e["dst"] in node_map]
    cross_edges = [e for e in edge_rows if e["cross_domain"] == 1]
    bridge_ratio = (
        round(len(cross_edges) / len(resolved_edges), 4) if resolved_edges else 0.0
    )

    stats = {
        "node_count": len(node_rows),
        "edge_count": len(edge_rows),
        "resolved_edge_count": len(resolved_edges),
        "dangling_edge_count": len(edge_rows) - len(resolved_edges),
        "cross_domain_edge_count": len(cross_edges),
        "cross_domain_bridge_ratio": bridge_ratio,
        "by_type": dict(sorted(by_type.items())),
        "by_domain": dict(sorted(by_domain.items())),
        "by_status": dict(sorted(by_status.items())),
        "by_rel": dict(sorted(by_rel.items())),
    }

    graph_payload = {
        "schema_version": SCHEMA_VERSION,
        "stats": stats,
        "nodes": [
            {
                "id": r["id"],
                "title": r["title"],
                "type": r["type"],
                "domain": r["domain"],
                "status": r["status"],
                "confidence": r["confidence"],
                "author": r["author"],
                "created": r["created"],
                "rel_path": r["rel_path"],
                "tags": json.loads(r["tags_json"]),
                "sources": json.loads(r["sources_json"]),
                "out_degree": r["out_degree"],
                "in_degree": r["in_degree"],
            }
            for r in node_rows
        ],
        "edges": [
            {
                "src": e["src"],
                "dst": e["dst"],
                "rel": e["rel"],
                "note": e["note"],
                "cross_domain": bool(e["cross_domain"]),
            }
            for e in edge_rows
        ],
    }

    atomic_write_text(
        root / "graph.json", json.dumps(graph_payload, indent=2, ensure_ascii=False) + "\n"
    )

    # Generate Obsidian MOC.md
    moc_lines: List[str] = [
        "# Erdős Problem #195 — Map of Content (MOC)",
        "",
        "> Auto-generated by `python 195/kg/kg.py index`. Do not edit manually; add/edit nodes under `nodes/` and re-index.",
        "",
        "## Graph Overview",
        "",
        f"- **Nodes:** {stats['node_count']}",
        f"- **Edges:** {stats['edge_count']} ({stats['resolved_edge_count']} resolved, {stats['dangling_edge_count']} dangling)",
        f"- **Cross-Domain Bridges:** {stats['cross_domain_edge_count']} (bridge ratio: {stats['cross_domain_bridge_ratio']:.2%})",
        "",
        "### Domain Distribution",
        "",
        "| Domain | Nodes |",
        "|---|---:|",
    ]
    for dom in VALID_DOMAINS:
        cnt = by_domain.get(dom, 0)
        if cnt > 0:
            moc_lines.append(f"| `{dom}` | {cnt} |")
    for dom, cnt in sorted(by_domain.items()):
        if dom not in VALID_DOMAINS:
            moc_lines.append(f"| `{dom}` | {cnt} |")

    moc_lines.extend(["", "## Nodes by Domain", ""])
    nodes_by_domain: Dict[str, List[sqlite3.Row]] = collections.defaultdict(list)
    for r in node_rows:
        nodes_by_domain[r["domain"]].append(r)

    for dom in sorted(nodes_by_domain.keys()):
        items = nodes_by_domain[dom]
        moc_lines.append(f"### `{dom}` ({len(items)})")
        moc_lines.append("")
        for r in items:
            deg = f"in:{r['in_degree']} out:{r['out_degree']}"
            moc_lines.append(
                f"- [[{r['id']}]] — {r['title']} (`{r['type']}`, *{r['status']}*, {deg})"
            )
        moc_lines.append("")

    moc_lines.extend(["## Nodes by Type", ""])
    nodes_by_type: Dict[str, List[sqlite3.Row]] = collections.defaultdict(list)
    for r in node_rows:
        nodes_by_type[r["type"]].append(r)

    for ntype in VALID_TYPES:
        items = nodes_by_type.get(ntype, [])
        if not items:
            continue
        moc_lines.append(f"### `{ntype}` ({len(items)})")
        moc_lines.append("")
        for r in items:
            moc_lines.append(f"- [[{r['id']}]] — {r['title']} (`{r['domain']}`, *{r['status']}*)")
        moc_lines.append("")

    if cross_edges:
        moc_lines.extend(
            [
                "## Cross-Domain Bridges",
                "",
                "| Source | Relation | Target | Domains | Note |",
                "|---|---|---|---|---|",
            ]
        )
        for e in cross_edges:
            s_dom = node_map[e["src"]]["domain"] if e["src"] in node_map else "?"
            d_dom = node_map[e["dst"]]["domain"] if e["dst"] in node_map else "dangling"
            note_escaped = e["note"].replace("|", "\\|")
            moc_lines.append(
                f"| [[{e['src']}]] | `{e['rel']}` | [[{e['dst']}]] | `{s_dom}` → `{d_dom}` | {note_escaped} |"
            )
        moc_lines.append("")

    holes = _compute_structural_holes(conn, min_nodes=2, max_edges=1)
    if holes["holes"]:
        moc_lines.extend(
            [
                "## Top Structural Holes (Candidate Langlands Bridges)",
                "",
                "| Domain A | Domain B | Nodes (A, B) | Connecting Edges | Priority |",
                "|---|---|---|---:|---:|",
            ]
        )
        for h in holes["holes"][:10]:
            moc_lines.append(
                f"| `{h['domain_a']}` | `{h['domain_b']}` | {h['count_a']}, {h['count_b']} | {h['connecting_edges']} | {h['priority']:.1f} |"
            )
        moc_lines.append("")

    atomic_write_text(root / "MOC.md", "\n".join(moc_lines))
    return stats


def build_index(root: Path) -> Tuple[Dict[str, Any], List[str]]:
    """Full parse of nodes/**/*.md -> SQLite index + graph.json + MOC.md."""
    nodes_dir = root / "nodes"
    db_path = root / ".kg_index.sqlite"
    with kg_lock(root):
        nodes, parse_errors = load_all_nodes(nodes_dir)
        conn = _connect_db(db_path)
        try:
            with conn:
                fts5_ok = _init_schema(conn)
                conn.execute("DELETE FROM edges")
                conn.execute("DELETE FROM nodes")
                conn.execute("DELETE FROM nodes_fts")

                for nd in nodes:
                    conn.execute(
                        """
                        INSERT INTO nodes (
                            id, title, type, domain, status, confidence, author, created,
                            rel_path, sources_json, tags_json, wikilinks_json, body
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            nd.id,
                            nd.title,
                            nd.type,
                            nd.domain,
                            nd.status,
                            nd.confidence,
                            nd.author,
                            nd.created,
                            nd.rel_path,
                            json.dumps(nd.sources, ensure_ascii=False),
                            json.dumps(nd.tags, ensure_ascii=False),
                            json.dumps(nd.wikilinks, ensure_ascii=False),
                            nd.body,
                        ),
                    )
                    conn.execute(
                        """
                        INSERT INTO nodes_fts (id, title, tags, body, domain, type)
                        VALUES (?, ?, ?, ?, ?, ?)
                        """,
                        (
                            nd.id,
                            nd.title,
                            " ".join(nd.tags),
                            nd.body,
                            nd.domain,
                            nd.type,
                        ),
                    )
                    for e in nd.edges:
                        conn.execute(
                            "INSERT INTO edges (src, dst, rel, note, cross_domain) VALUES (?, ?, ?, ?, 0)",
                            (nd.id, e.to, e.rel, e.note),
                        )

                _recompute_degrees_and_cross_domain(conn)
                now_iso = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                conn.executemany(
                    "INSERT OR REPLACE INTO meta (key, value) VALUES (?, ?)",
                    [
                        ("schema_version", SCHEMA_VERSION),
                        ("indexed_at", now_iso),
                        ("fts5_enabled", "1" if fts5_ok else "0"),
                        ("node_count", str(len(nodes))),
                    ],
                )
            stats = _export_artifacts_from_db(root, conn)
        finally:
            conn.close()
    return stats, parse_errors


def incremental_upsert_node(root: Path, node: Node) -> Dict[str, Any]:
    """
    Incrementally upsert a single parsed Node into .kg_index.sqlite (or trigger
    a full build if the DB does not exist yet), then refresh graph.json & MOC.md.
    Caller must hold kg_lock(root).
    """
    db_path = root / ".kg_index.sqlite"
    if not db_path.exists():
        # Release lock not needed since we do a direct DB build inside helper
        nodes, _ = load_all_nodes(root / "nodes")
        conn = _connect_db(db_path)
        try:
            with conn:
                fts5_ok = _init_schema(conn)
                for nd in nodes:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO nodes (
                            id, title, type, domain, status, confidence, author, created,
                            rel_path, sources_json, tags_json, wikilinks_json, body
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            nd.id, nd.title, nd.type, nd.domain, nd.status,
                            nd.confidence, nd.author, nd.created, nd.rel_path,
                            json.dumps(nd.sources, ensure_ascii=False),
                            json.dumps(nd.tags, ensure_ascii=False),
                            json.dumps(nd.wikilinks, ensure_ascii=False),
                            nd.body,
                        ),
                    )
                    conn.execute(
                        "INSERT INTO nodes_fts (id, title, tags, body, domain, type) VALUES (?, ?, ?, ?, ?, ?)",
                        (nd.id, nd.title, " ".join(nd.tags), nd.body, nd.domain, nd.type),
                    )
                    for e in nd.edges:
                        conn.execute(
                            "INSERT INTO edges (src, dst, rel, note, cross_domain) VALUES (?, ?, ?, ?, 0)",
                            (nd.id, e.to, e.rel, e.note),
                        )
                _recompute_degrees_and_cross_domain(conn)
                now_iso = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                conn.executemany(
                    "INSERT OR REPLACE INTO meta (key, value) VALUES (?, ?)",
                    [
                        ("schema_version", SCHEMA_VERSION),
                        ("indexed_at", now_iso),
                        ("fts5_enabled", "1" if fts5_ok else "0"),
                        ("node_count", str(len(nodes))),
                    ],
                )
            return _export_artifacts_from_db(root, conn)
        finally:
            conn.close()

    conn = _connect_db(db_path)
    try:
        with conn:
            conn.execute("DELETE FROM edges WHERE src = ?", (node.id,))
            conn.execute("DELETE FROM nodes_fts WHERE id = ?", (node.id,))
            conn.execute(
                """
                INSERT OR REPLACE INTO nodes (
                    id, title, type, domain, status, confidence, author, created,
                    rel_path, sources_json, tags_json, wikilinks_json, body
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    node.id,
                    node.title,
                    node.type,
                    node.domain,
                    node.status,
                    node.confidence,
                    node.author,
                    node.created,
                    node.rel_path,
                    json.dumps(node.sources, ensure_ascii=False),
                    json.dumps(node.tags, ensure_ascii=False),
                    json.dumps(node.wikilinks, ensure_ascii=False),
                    node.body,
                ),
            )
            conn.execute(
                """
                INSERT INTO nodes_fts (id, title, tags, body, domain, type)
                VALUES (?, ?, ?, ?, ?, ?)
                """,
                (
                    node.id,
                    node.title,
                    " ".join(node.tags),
                    node.body,
                    node.domain,
                    node.type,
                ),
            )
            for e in node.edges:
                conn.execute(
                    "INSERT INTO edges (src, dst, rel, note, cross_domain) VALUES (?, ?, ?, ?, 0)",
                    (node.id, e.to, e.rel, e.note),
                )
            _recompute_degrees_and_cross_domain(conn)
            now_iso = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            count = conn.execute("SELECT COUNT(*) FROM nodes").fetchone()[0]
            conn.executemany(
                "INSERT OR REPLACE INTO meta (key, value) VALUES (?, ?)",
                [("indexed_at", now_iso), ("node_count", str(count))],
            )
        return _export_artifacts_from_db(root, conn)
    finally:
        conn.close()


def ensure_db(root: Path) -> sqlite3.Connection:
    db_path = root / ".kg_index.sqlite"
    if not db_path.exists():
        build_index(root)
    return _connect_db(db_path)


# ---------------------------------------------------------------------------
# Search, Graph Traversal, Bridges, Structural Holes & Gaps
# ---------------------------------------------------------------------------

def _build_fts5_query(raw_query: str) -> str:
    """
    Convert user search input into safe FTS5 MATCH syntax.
    Preserves quoted phrases and quotes tokens containing punctuation (like `4-AP`, `p-adic`).
    """
    parts: List[str] = []
    for match in re.finditer(r'"([^"]+)"|(\S+)', raw_query):
        phrase = match.group(1)
        token = match.group(2)
        if phrase is not None:
            clean = phrase.replace('"', '""').strip()
            if clean:
                parts.append(f'"{clean}"')
        elif token is not None:
            if token.upper() in ("OR", "AND", "NOT") and parts:
                parts.append(token.upper())
            else:
                clean = token.replace('"', '""')
                if re.fullmatch(r"[A-Za-z0-9_]+\*?", clean):
                    parts.append(clean)
                else:
                    parts.append(f'"{clean}"')
    # Ensure query doesn't end with dangling boolean operator
    while parts and parts[-1] in ("OR", "AND", "NOT"):
        parts.pop()
    return " ".join(parts)


def _fallback_snippet(body: str, title: str, terms: List[str], max_len: int = 160) -> str:
    clean_body = re.sub(r"\s+", " ", body).strip()
    if not clean_body:
        return title[:max_len]
    lower = clean_body.lower()
    pos = -1
    for t in terms:
        idx = lower.find(t.lower())
        if idx >= 0 and (pos < 0 or idx < pos):
            pos = idx
    if pos < 0:
        return clean_body[:max_len] + ("..." if len(clean_body) > max_len else "")
    start = max(0, pos - 50)
    end = min(len(clean_body), pos + max_len - 50)
    prefix = "..." if start > 0 else ""
    suffix = "..." if end < len(clean_body) else ""
    return prefix + clean_body[start:end] + suffix


def query_nodes(
    conn: sqlite3.Connection,
    terms: str,
    *,
    node_type: Optional[str] = None,
    domain: Optional[str] = None,
    status: Optional[str] = None,
    limit: int = 20,
) -> List[Dict[str, Any]]:
    meta_row = conn.execute("SELECT value FROM meta WHERE key = 'fts5_enabled'").fetchone()
    fts5_enabled = bool(meta_row and meta_row["value"] == "1")

    filters: List[str] = []
    filter_params: List[Any] = []
    if node_type:
        filters.append("n.type = ?")
        filter_params.append(node_type)
    if domain:
        filters.append("n.domain = ?")
        filter_params.append(domain)
    if status:
        filters.append("n.status = ?")
        filter_params.append(status)

    terms_clean = terms.strip()
    if not terms_clean:
        where_sql = ("WHERE " + " AND ".join(filters)) if filters else ""
        sql = f"""
            SELECT n.id, n.title, n.type, n.domain, n.status, n.body,
                   n.out_degree, n.in_degree
            FROM nodes n
            {where_sql}
            ORDER BY (n.in_degree + n.out_degree) DESC, n.id ASC
            LIMIT ?
        """
        rows = conn.execute(sql, (*filter_params, limit)).fetchall()
        return [
            {
                "id": r["id"],
                "title": r["title"],
                "type": r["type"],
                "domain": r["domain"],
                "status": r["status"],
                "snippet": _fallback_snippet(r["body"], r["title"], []),
                "out_degree": r["out_degree"],
                "in_degree": r["in_degree"],
                "score": 0.0,
            }
            for r in rows
        ]

    if fts5_enabled:
        fts_query = _build_fts5_query(terms_clean)
        if fts_query:
            where_clauses = ["nodes_fts MATCH ?"] + filters
            where_sql = "WHERE " + " AND ".join(where_clauses)
            sql = f"""
                SELECT n.id, n.title, n.type, n.domain, n.status, n.body,
                       n.out_degree, n.in_degree,
                       bm25(nodes_fts, 8.0, 4.0, 1.5, 2.0, 2.0) AS rank_score,
                       snippet(nodes_fts, 3, '[', ']', '...', 22) AS snip
                FROM nodes_fts
                JOIN nodes n ON n.id = nodes_fts.id
                {where_sql}
                ORDER BY rank_score ASC, (n.in_degree + n.out_degree) DESC
                LIMIT ?
            """
            try:
                rows = conn.execute(sql, (fts_query, *filter_params, limit)).fetchall()
                raw_tokens = re.findall(r"[A-Za-z0-9_-]+", terms_clean)
                results: List[Dict[str, Any]] = []
                for r in rows:
                    snip = re.sub(r"\s+", " ", (r["snip"] or "")).strip()
                    if not snip:
                        snip = _fallback_snippet(r["body"], r["title"], raw_tokens)
                    results.append(
                        {
                            "id": r["id"],
                            "title": r["title"],
                            "type": r["type"],
                            "domain": r["domain"],
                            "status": r["status"],
                            "snippet": snip,
                            "out_degree": r["out_degree"],
                            "in_degree": r["in_degree"],
                            "score": round(-float(r["rank_score"]), 4),
                        }
                    )
                if results:
                    return results
            except sqlite3.OperationalError:
                pass

    # Fallback substring / token scorer (also catches punctuation-only or non-FTS5 queries)
    where_sql = ("WHERE " + " AND ".join(filters)) if filters else ""
    rows = conn.execute(
        f"""
        SELECT n.id, n.title, n.type, n.domain, n.status, n.tags_json, n.body,
               n.out_degree, n.in_degree
        FROM nodes n
        {where_sql}
        """,
        tuple(filter_params),
    ).fetchall()
    tokens = [t.lower() for t in re.findall(r"\S+", terms_clean) if t.strip()]
    scored: List[Tuple[float, sqlite3.Row]] = []
    for r in rows:
        title_l = r["title"].lower()
        tags_l = " ".join(json.loads(r["tags_json"])).lower()
        body_l = r["body"].lower()
        id_l = r["id"].lower()
        score = 0.0
        matched_all = True
        for tok in tokens:
            t_score = 0.0
            if tok in id_l:
                t_score += 6.0
            if tok in title_l:
                t_score += 5.0
            if tok in tags_l:
                t_score += 3.0
            cnt = body_l.count(tok)
            if cnt:
                t_score += min(5.0, float(cnt))
            if t_score == 0.0:
                matched_all = False
            score += t_score
        if score > 0.0:
            if matched_all:
                score += 10.0
            scored.append((score, r))
    scored.sort(key=lambda item: (-item[0], item[1]["id"]))
    return [
        {
            "id": r["id"],
            "title": r["title"],
            "type": r["type"],
            "domain": r["domain"],
            "status": r["status"],
            "snippet": _fallback_snippet(r["body"], r["title"], tokens),
            "out_degree": r["out_degree"],
            "in_degree": r["in_degree"],
            "score": round(sc, 4),
        }
        for sc, r in scored[:limit]
    ]


def get_node_detail(conn: sqlite3.Connection, node_id: str) -> Optional[Dict[str, Any]]:
    row = conn.execute("SELECT * FROM nodes WHERE id = ?", (node_id,)).fetchone()
    if row is None:
        return None
    out_edges = conn.execute(
        """
        SELECT e.src, e.dst, e.rel, e.note, e.cross_domain,
               n.title AS target_title, n.domain AS target_domain, n.type AS target_type
        FROM edges e
        LEFT JOIN nodes n ON n.id = e.dst
        WHERE e.src = ?
        ORDER BY e.id ASC
        """,
        (node_id,),
    ).fetchall()
    in_edges = conn.execute(
        """
        SELECT e.src, e.dst, e.rel, e.note, e.cross_domain,
               n.title AS source_title, n.domain AS source_domain, n.type AS source_type
        FROM edges e
        LEFT JOIN nodes n ON n.id = e.src
        WHERE e.dst = ?
        ORDER BY e.id ASC
        """,
        (node_id,),
    ).fetchall()
    return {
        "id": row["id"],
        "title": row["title"],
        "type": row["type"],
        "domain": row["domain"],
        "status": row["status"],
        "confidence": row["confidence"],
        "author": row["author"],
        "created": row["created"],
        "rel_path": row["rel_path"],
        "sources": json.loads(row["sources_json"]),
        "tags": json.loads(row["tags_json"]),
        "wikilinks": json.loads(row["wikilinks_json"]),
        "out_degree": row["out_degree"],
        "in_degree": row["in_degree"],
        "body": row["body"],
        "outgoing_edges": [dict(e) for e in out_edges],
        "incoming_edges": [dict(e) for e in in_edges],
    }


def bfs_neighbors(
    conn: sqlite3.Connection,
    start_id: str,
    *,
    depth: int = 2,
    rels: Optional[Set[str]] = None,
    direction: str = "both",
) -> Optional[Dict[str, Any]]:
    start = conn.execute(
        "SELECT id, title, type, domain, status FROM nodes WHERE id = ?", (start_id,)
    ).fetchone()
    if start is None:
        return None

    node_meta: Dict[str, Dict[str, Any]] = {
        r["id"]: dict(r)
        for r in conn.execute("SELECT id, title, type, domain, status FROM nodes").fetchall()
    }
    all_edges = conn.execute("SELECT src, dst, rel, note FROM edges").fetchall()

    adj: Dict[str, List[Dict[str, Any]]] = collections.defaultdict(list)
    for e in all_edges:
        if rels and e["rel"] not in rels:
            continue
        if direction in ("both", "out"):
            adj[e["src"]].append(
                {"neighbor": e["dst"], "dir": "out", "rel": e["rel"], "note": e["note"]}
            )
        if direction in ("both", "in"):
            adj[e["dst"]].append(
                {"neighbor": e["src"], "dir": "in", "rel": e["rel"], "note": e["note"]}
            )

    visited: Dict[str, int] = {start_id: 0}
    layers: Dict[int, List[Dict[str, Any]]] = collections.defaultdict(list)
    queue: collections.deque[Tuple[str, int]] = collections.deque([(start_id, 0)])

    while queue:
        cur, dist = queue.popleft()
        if dist >= depth:
            continue
        for step in adj.get(cur, []):
            nxt = step["neighbor"]
            nxt_dist = dist + 1
            if nxt not in visited:
                visited[nxt] = nxt_dist
                meta = node_meta.get(nxt)
                layers[nxt_dist].append(
                    {
                        "id": nxt,
                        "via": cur,
                        "dir": step["dir"],
                        "rel": step["rel"],
                        "note": step["note"],
                        "title": meta["title"] if meta else "[dangling]",
                        "type": meta["type"] if meta else "dangling",
                        "domain": meta["domain"] if meta else "unknown",
                        "status": meta["status"] if meta else "missing",
                    }
                )
                if nxt in node_meta:
                    queue.append((nxt, nxt_dist))

    return {
        "root": dict(start),
        "depth": depth,
        "direction": direction,
        "rels": sorted(rels) if rels else [],
        "layers": {str(k): v for k, v in sorted(layers.items())},
        "total_neighbors": sum(len(v) for v in layers.values()),
    }


def _bfs_shortest_path(
    adj: Dict[str, List[Dict[str, str]]], src: str, dst: str
) -> Optional[List[Dict[str, str]]]:
    if src == dst:
        return []
    visited: Set[str] = {src}
    parent: Dict[str, Tuple[str, Dict[str, str]]] = {}
    queue: collections.deque[str] = collections.deque([src])
    while queue:
        cur = queue.popleft()
        for edge in adj.get(cur, []):
            nxt = edge["to"]
            if nxt in visited:
                continue
            visited.add(nxt)
            parent[nxt] = (cur, edge)
            if nxt == dst:
                path: List[Dict[str, str]] = []
                node = dst
                while node != src:
                    prev, e_info = parent[node]
                    path.append(
                        {
                            "from": prev,
                            "to": node,
                            "rel": e_info["rel"],
                            "dir": e_info["dir"],
                            "note": e_info["note"],
                        }
                    )
                    node = prev
                path.reverse()
                return path
            queue.append(nxt)
    return None


def shortest_paths(conn: sqlite3.Connection, src: str, dst: str) -> Dict[str, Any]:
    existing = {r["id"] for r in conn.execute("SELECT id FROM nodes").fetchall()}
    missing = [nid for nid in (src, dst) if nid not in existing]
    if missing:
        return {"error": f"Unknown node id(s): {', '.join(missing)}"}

    edges = conn.execute("SELECT src, dst, rel, note FROM edges").fetchall()
    dir_adj: Dict[str, List[Dict[str, str]]] = collections.defaultdict(list)
    undir_adj: Dict[str, List[Dict[str, str]]] = collections.defaultdict(list)
    for e in edges:
        dir_adj[e["src"]].append(
            {"to": e["dst"], "rel": e["rel"], "dir": "forward", "note": e["note"]}
        )
        undir_adj[e["src"]].append(
            {"to": e["dst"], "rel": e["rel"], "dir": "forward", "note": e["note"]}
        )
        undir_adj[e["dst"]].append(
            {"to": e["src"], "rel": e["rel"], "dir": "reverse", "note": e["note"]}
        )

    directed_path = _bfs_shortest_path(dir_adj, src, dst)
    undirected_path = _bfs_shortest_path(undir_adj, src, dst)
    return {
        "src": src,
        "dst": dst,
        "directed": directed_path,
        "undirected": undirected_path,
    }


def _compute_structural_holes(
    conn: sqlite3.Connection, *, min_nodes: int = 2, max_edges: int = 1
) -> Dict[str, Any]:
    dom_counts = {
        r["domain"]: r["cnt"]
        for r in conn.execute("SELECT domain, COUNT(*) AS cnt FROM nodes GROUP BY domain").fetchall()
    }
    pair_edges: Dict[Tuple[str, str], int] = collections.Counter()
    rows = conn.execute(
        """
        SELECT s.domain AS sd, d.domain AS dd
        FROM edges e
        JOIN nodes s ON s.id = e.src
        JOIN nodes d ON d.id = e.dst
        WHERE s.domain != d.domain
        """
    ).fetchall()
    for r in rows:
        a, b = sorted((r["sd"], r["dd"]))
        pair_edges[(a, b)] += 1

    active_domains = sorted(d for d, c in dom_counts.items() if c >= min_nodes)
    fallback_used = False
    if len(active_domains) < 2:
        # Early-stage graph fallback: inspect all domains with >= 1 node
        active_domains = sorted(d for d, c in dom_counts.items() if c >= 1)
        fallback_used = True

    holes: List[Dict[str, Any]] = []
    for i in range(len(active_domains)):
        for j in range(i + 1, len(active_domains)):
            da, db = active_domains[i], active_domains[j]
            ec = pair_edges.get((da, db), 0)
            if ec <= max_edges:
                ca, cb = dom_counts[da], dom_counts[db]
                priority = (ca * cb) / (1.0 + ec)
                holes.append(
                    {
                        "domain_a": da,
                        "domain_b": db,
                        "count_a": ca,
                        "count_b": cb,
                        "connecting_edges": ec,
                        "priority": round(priority, 2),
                    }
                )
    holes.sort(key=lambda h: (-h["priority"], h["connecting_edges"], h["domain_a"], h["domain_b"]))
    unexplored = [d for d in VALID_DOMAINS if dom_counts.get(d, 0) == 0]
    return {
        "min_nodes_used": 1 if fallback_used else min_nodes,
        "max_edges": max_edges,
        "holes": holes,
        "unexplored_domains": unexplored,
    }


def analyze_bridges(
    conn: sqlite3.Connection, *, min_nodes: int = 2, max_edges: int = 1
) -> Dict[str, Any]:
    rows = conn.execute(
        """
        SELECT e.src, e.dst, e.rel, e.note, e.cross_domain,
               s.title AS src_title, s.domain AS src_domain, s.type AS src_type,
               d.title AS dst_title, d.domain AS dst_domain, d.type AS dst_type
        FROM edges e
        LEFT JOIN nodes s ON s.id = e.src
        LEFT JOIN nodes d ON d.id = e.dst
        WHERE e.cross_domain = 1
           OR e.rel IN ('bridges', 'analogous_to')
           OR (s.domain IS NOT NULL AND d.domain IS NOT NULL AND s.domain != d.domain)
        ORDER BY e.src ASC, e.dst ASC
        """
    ).fetchall()
    bridge_edges = [dict(r) for r in rows]
    holes_info = _compute_structural_holes(conn, min_nodes=min_nodes, max_edges=max_edges)
    return {
        "bridge_edges": bridge_edges,
        "structural_holes": holes_info["holes"],
        "min_nodes_used": holes_info["min_nodes_used"],
        "max_edges": holes_info["max_edges"],
        "unexplored_domains": holes_info["unexplored_domains"],
    }


def analyze_gaps(conn: sqlite3.Connection) -> Dict[str, Any]:
    open_hypotheses = [
        dict(r)
        for r in conn.execute(
            """
            SELECT id, title, type, domain, status, confidence, in_degree, out_degree
            FROM nodes
            WHERE type IN ('hypothesis', 'conjecture')
              AND status IN ('open', 'conjectured', 'experimental')
            ORDER BY (in_degree + out_degree) DESC, id ASC
            """
        ).fetchall()
    ]

    untested_bridges = [
        dict(r)
        for r in conn.execute(
            """
            SELECT n.id, n.title, n.domain, n.status, n.confidence, n.in_degree, n.out_degree
            FROM nodes n
            WHERE n.type = 'bridge'
              AND n.status IN ('open', 'conjectured')
              AND NOT EXISTS (
                  SELECT 1 FROM edges e
                  WHERE e.dst = n.id AND e.rel IN ('tests', 'formalizes', 'witnesses')
              )
            ORDER BY (n.in_degree + n.out_degree) DESC, n.id ASC
            """
        ).fetchall()
    ]

    unproven_lemmas = [
        dict(r)
        for r in conn.execute(
            """
            SELECT id, title, type, domain, status, confidence, in_degree, out_degree
            FROM nodes
            WHERE type IN ('lemma', 'theorem')
              AND status NOT IN ('proven', 'formalized')
            ORDER BY (in_degree + out_degree) DESC, id ASC
            """
        ).fetchall()
    ]

    dead_ends = [
        dict(r)
        for r in conn.execute(
            """
            SELECT id, title, type, domain, status, (in_degree + out_degree) AS total_degree,
                   in_degree, out_degree
            FROM nodes
            WHERE type IN ('dead-end', 'obstruction')
            ORDER BY total_degree DESC, id ASC
            """
        ).fetchall()
    ]

    unformalized_proven = [
        dict(r)
        for r in conn.execute(
            """
            SELECT n.id, n.title, n.type, n.domain, n.status, n.in_degree, n.out_degree
            FROM nodes n
            WHERE n.type IN ('theorem', 'lemma', 'construction')
              AND n.status = 'proven'
              AND NOT EXISTS (
                  SELECT 1 FROM edges e WHERE e.dst = n.id AND e.rel = 'formalizes'
              )
            ORDER BY (n.in_degree + n.out_degree) DESC, n.id ASC
            """
        ).fetchall()
    ]

    return {
        "open_hypotheses": open_hypotheses,
        "untested_bridges": untested_bridges,
        "unproven_lemmas": unproven_lemmas,
        "high_degree_dead_ends": dead_ends,
        "unformalized_proven": unformalized_proven,
    }


def validate_graph(root: Path) -> Dict[str, Any]:
    """Validate all nodes directly from disk (independent of SQLite cache)."""
    nodes_dir = root / "nodes"
    nodes, schema_errors = load_all_nodes(nodes_dir)
    node_ids = {nd.id for nd in nodes}

    valid_edges = 0
    dangling_edges: List[Dict[str, str]] = []
    dangling_wikilinks: List[Dict[str, str]] = []
    in_deg: Dict[str, int] = collections.Counter()
    out_deg: Dict[str, int] = collections.Counter()

    for nd in nodes:
        for e in nd.edges:
            if e.to in node_ids:
                valid_edges += 1
                out_deg[nd.id] += 1
                in_deg[e.to] += 1
            else:
                dangling_edges.append(
                    {"src": nd.id, "rel_path": nd.rel_path, "to": e.to, "rel": e.rel}
                )
        for wl in nd.wikilinks:
            if wl not in node_ids:
                dangling_wikilinks.append({"src": nd.id, "rel_path": nd.rel_path, "target": wl})

    orphans = [
        {"id": nd.id, "rel_path": nd.rel_path, "type": nd.type, "domain": nd.domain}
        for nd in nodes
        if in_deg[nd.id] == 0 and out_deg[nd.id] == 0
    ]

    return {
        "node_count": len(nodes),
        "valid_edge_count": valid_edges,
        "schema_errors": schema_errors,
        "dangling_edges": dangling_edges,
        "dangling_wikilinks": dangling_wikilinks,
        "orphan_nodes": orphans,
    }


def compute_stats(conn: sqlite3.Connection) -> Dict[str, Any]:
    nodes = conn.execute(
        "SELECT id, title, type, domain, status, confidence, author, in_degree, out_degree FROM nodes"
    ).fetchall()
    edges = conn.execute("SELECT src, dst, rel, cross_domain FROM edges").fetchall()
    node_ids = {r["id"] for r in nodes}

    resolved_edges = [e for e in edges if e["dst"] in node_ids]
    cross_edges = [e for e in edges if e["cross_domain"] == 1]
    bridge_ratio = (
        round(len(cross_edges) / len(resolved_edges), 4) if resolved_edges else 0.0
    )

    top_hubs = sorted(
        nodes, key=lambda r: (-(r["in_degree"] + r["out_degree"]), r["id"])
    )[:5]

    return {
        "node_count": len(nodes),
        "edge_count": len(edges),
        "resolved_edge_count": len(resolved_edges),
        "dangling_edge_count": len(edges) - len(resolved_edges),
        "cross_domain_edge_count": len(cross_edges),
        "cross_domain_bridge_ratio": bridge_ratio,
        "by_type": dict(sorted(collections.Counter(r["type"] for r in nodes).items())),
        "by_domain": dict(sorted(collections.Counter(r["domain"] for r in nodes).items())),
        "by_status": dict(sorted(collections.Counter(r["status"] for r in nodes).items())),
        "by_confidence": dict(sorted(collections.Counter(r["confidence"] for r in nodes).items())),
        "by_author": dict(sorted(collections.Counter(r["author"] for r in nodes).items())),
        "by_rel": dict(sorted(collections.Counter(e["rel"] for e in edges).items())),
        "top_hubs": [
            {
                "id": r["id"],
                "title": r["title"],
                "in_degree": r["in_degree"],
                "out_degree": r["out_degree"],
                "total_degree": r["in_degree"] + r["out_degree"],
            }
            for r in top_hubs
        ],
    }


# ---------------------------------------------------------------------------
# Mutations: add-node and add-edge
# ---------------------------------------------------------------------------

def _parse_edge_spec(spec: str) -> Edge:
    parts = spec.split(":", 2)
    if len(parts) < 2:
        raise ValueError(f"Invalid --edge spec '{spec}' (expected to:rel:note)")
    to_id = parts[0].strip()
    rel = parts[1].strip()
    note = parts[2].strip() if len(parts) == 3 else ""
    if not SLUG_RE.match(to_id):
        raise ValueError(f"Invalid edge target id '{to_id}'")
    if rel not in VALID_RELS:
        raise ValueError(f"Invalid edge rel '{rel}' (valid: {', '.join(VALID_RELS)})")
    return Edge(to=to_id, rel=rel, note=note)


def _split_csv_args(values: Optional[Sequence[str]]) -> List[str]:
    out: List[str] = []
    if not values:
        return out
    for raw in values:
        for item in raw.split(","):
            s = item.strip()
            if s and s not in out:
                out.append(s)
    return out


def cmd_add_node(root: Path, args: argparse.Namespace) -> int:
    # Sanitize subdir
    subdir_clean = args.subdir.strip().replace("\\", "/").strip("/")
    if not subdir_clean or ".." in subdir_clean.split("/") or Path(subdir_clean).is_absolute():
        print(f"ERROR: Invalid --subdir '{args.subdir}'", file=sys.stderr)
        return 1

    node_id = args.id.strip()
    if not SLUG_RE.match(node_id):
        print(f"ERROR: Invalid --id '{node_id}' (must match ^[a-z0-9][a-z0-9-]*$)", file=sys.stderr)
        return 1

    if args.type not in VALID_TYPES:
        print(f"ERROR: Invalid --type '{args.type}'", file=sys.stderr)
        return 1
    if args.domain not in VALID_DOMAINS:
        print(f"ERROR: Invalid --domain '{args.domain}'", file=sys.stderr)
        return 1
    if args.status not in VALID_STATUSES:
        print(f"ERROR: Invalid --status '{args.status}'", file=sys.stderr)
        return 1
    if args.confidence not in VALID_CONFIDENCES:
        print(f"ERROR: Invalid --confidence '{args.confidence}'", file=sys.stderr)
        return 1

    created = args.created or datetime.date.today().isoformat()
    if not DATE_RE.match(created):
        print(f"ERROR: Invalid --created date '{created}' (expected YYYY-MM-DD)", file=sys.stderr)
        return 1

    try:
        edges = [_parse_edge_spec(spec) for spec in (args.edge or [])]
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    if args.body_file:
        body_path = Path(args.body_file)
        if not body_path.is_file():
            print(f"ERROR: --body-file not found: {body_path}", file=sys.stderr)
            return 1
        body = body_path.read_text(encoding="utf-8")
    else:
        body = args.body or ""

    tags = _split_csv_args(args.tags)
    sources = _split_csv_args(args.sources)
    nodes_dir = root / "nodes"
    target_path = nodes_dir / Path(subdir_clean) / f"{node_id}.md"

    with kg_lock(root):
        # Collision check across ALL subdirs
        existing_nodes, _ = load_all_nodes(nodes_dir)
        for existing in existing_nodes:
            if existing.id == node_id:
                if not args.overwrite or existing.abs_path.resolve() != target_path.resolve():
                    print(
                        f"ERROR: Node id '{node_id}' already exists at nodes/{existing.rel_path}",
                        file=sys.stderr,
                    )
                    return 1
        if target_path.exists() and not args.overwrite:
            print(f"ERROR: Target file already exists: {target_path}", file=sys.stderr)
            return 1

        md_text = serialize_node_markdown(
            node_id=node_id,
            title=args.title.strip(),
            node_type=args.type,
            domain=args.domain,
            status=args.status,
            confidence=args.confidence,
            author=args.author.strip(),
            created=created,
            sources=sources,
            tags=tags,
            edges=edges,
            body=body,
        )
        atomic_write_text(target_path, md_text)
        parsed, parse_errs = parse_node_file(target_path, nodes_dir)
        if parsed is None or parse_errs:
            print(f"ERROR: Newly written node failed validation: {parse_errs}", file=sys.stderr)
            return 1
        stats = incremental_upsert_node(root, parsed)

    print(
        f"Added node '{node_id}' -> nodes/{parsed.rel_path} "
        f"(total nodes: {stats['node_count']}, edges: {stats['edge_count']})"
    )
    return 0


def cmd_add_edge(root: Path, args: argparse.Namespace) -> int:
    src_id = args.src.strip()
    dst_id = args.dst.strip()
    rel = args.rel.strip()
    note = args.note.strip()

    if not SLUG_RE.match(dst_id):
        print(f"ERROR: Invalid --to id '{dst_id}'", file=sys.stderr)
        return 1
    if rel not in VALID_RELS:
        print(f"ERROR: Invalid --rel '{rel}' (valid: {', '.join(VALID_RELS)})", file=sys.stderr)
        return 1

    nodes_dir = root / "nodes"
    with kg_lock(root):
        existing_nodes, _ = load_all_nodes(nodes_dir)
        src_node = next((nd for nd in existing_nodes if nd.id == src_id), None)
        if src_node is None:
            print(f"ERROR: Source node '{src_id}' not found under {nodes_dir}", file=sys.stderr)
            return 1

        if not args.allow_duplicate:
            for e in src_node.edges:
                if e.to == dst_id and e.rel == rel:
                    print(
                        f"ERROR: Edge {src_id} --[{rel}]--> {dst_id} already exists "
                        "(pass --allow-duplicate to add anyway)",
                        file=sys.stderr,
                    )
                    return 1

        raw_text = src_node.abs_path.read_text(encoding="utf-8")
        new_edge = Edge(to=dst_id, rel=rel, note=note)
        updated_text = append_edge_to_markdown(raw_text, new_edge)
        atomic_write_text(src_node.abs_path, updated_text)

        parsed, parse_errs = parse_node_file(src_node.abs_path, nodes_dir)
        if parsed is None or parse_errs:
            print(f"ERROR: Updated node failed validation: {parse_errs}", file=sys.stderr)
            return 1
        stats = incremental_upsert_node(root, parsed)

    print(
        f"Added edge: {src_id} --[{rel}]--> {dst_id} "
        f"(total edges: {stats['edge_count']}, cross-domain: {stats['cross_domain_edge_count']})"
    )
    return 0


# ---------------------------------------------------------------------------
# CLI Formatters & Dispatch
# ---------------------------------------------------------------------------

def cmd_index(root: Path, args: argparse.Namespace) -> int:
    stats, parse_errors = build_index(root)
    if args.json:
        print(json.dumps({"stats": stats, "parse_errors": parse_errors}, indent=2))
    else:
        print(
            f"Indexed {stats['node_count']} nodes and {stats['edge_count']} edges "
            f"({stats['resolved_edge_count']} resolved, {stats['dangling_edge_count']} dangling, "
            f"{stats['cross_domain_edge_count']} cross-domain)."
        )
        print(f"Updated: {root / '.kg_index.sqlite'}, {root / 'graph.json'}, {root / 'MOC.md'}")
        if parse_errors:
            print(f"Warnings/schema errors ({len(parse_errors)}):", file=sys.stderr)
            for err in parse_errors:
                print(f"  - {err}", file=sys.stderr)
    return 0


def cmd_query(root: Path, args: argparse.Namespace) -> int:
    conn = ensure_db(root)
    try:
        terms = " ".join(args.terms).strip()
        results = query_nodes(
            conn,
            terms,
            node_type=args.type,
            domain=args.domain,
            status=args.status,
            limit=args.limit,
        )
    finally:
        conn.close()

    if args.json:
        print(json.dumps(results, indent=2, ensure_ascii=False))
        return 0

    if not results:
        print("No matching nodes found.")
        return 0

    for idx, r in enumerate(results, 1):
        print(
            f"{idx}. {r['id']}  [{r['type']} | {r['domain']} | {r['status']}]  "
            f"(out:{r['out_degree']} in:{r['in_degree']})"
        )
        print(f"   Title:   {r['title']}")
        print(f"   Snippet: {r['snippet']}")
    return 0


def cmd_show(root: Path, args: argparse.Namespace) -> int:
    conn = ensure_db(root)
    try:
        detail = get_node_detail(conn, args.id)
    finally:
        conn.close()

    if detail is None:
        print(f"ERROR: Node '{args.id}' not found.", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(detail, indent=2, ensure_ascii=False))
        return 0

    print(f"ID:         {detail['id']}")
    print(f"Title:      {detail['title']}")
    print(
        f"Meta:       type={detail['type']} | domain={detail['domain']} | "
        f"status={detail['status']} | confidence={detail['confidence']}"
    )
    print(f"Author:     {detail['author']} ({detail['created']})")
    print(f"Path:       nodes/{detail['rel_path']}")
    print(f"Tags:       {', '.join(detail['tags']) if detail['tags'] else '(none)'}")
    if detail["sources"]:
        print("Sources:")
        for s in detail["sources"]:
            print(f"  - {s}")
    print(f"\nOutgoing Edges ({len(detail['outgoing_edges'])}):")
    if detail["outgoing_edges"]:
        for e in detail["outgoing_edges"]:
            target_info = (
                f"{e['target_title']} [{e['target_domain']}]"
                if e["target_title"]
                else "[dangling]"
            )
            print(f"  --[{e['rel']}]--> {e['dst']} ({target_info})")
            if e["note"]:
                print(f"      note: {e['note']}")
    else:
        print("  (none)")

    print(f"\nIncoming Edges ({len(detail['incoming_edges'])}):")
    if detail["incoming_edges"]:
        for e in detail["incoming_edges"]:
            src_info = (
                f"{e['source_title']} [{e['source_domain']}]"
                if e["source_title"]
                else "[unknown]"
            )
            print(f"  <--[{e['rel']}]-- {e['src']} ({src_info})")
            if e["note"]:
                print(f"      note: {e['note']}")
    else:
        print("  (none)")

    print("\n--- Body ---")
    print(detail["body"].rstrip())
    return 0


def cmd_neighbors(root: Path, args: argparse.Namespace) -> int:
    rels: Optional[Set[str]] = None
    if args.rel:
        rels = set(_split_csv_args(args.rel))
    conn = ensure_db(root)
    try:
        res = bfs_neighbors(
            conn, args.id, depth=args.depth, rels=rels, direction=args.direction
        )
    finally:
        conn.close()

    if res is None:
        print(f"ERROR: Node '{args.id}' not found.", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0

    r = res["root"]
    print(
        f"Neighborhood of {r['id']} ({r['title']}) "
        f"[depth<={res['depth']}, dir={res['direction']}]"
    )
    if res["total_neighbors"] == 0:
        print("  (no neighbors found)")
        return 0
    for hop, items in res["layers"].items():
        print(f"\nHop {hop} ({len(items)}):")
        for it in items:
            arrow = f"--[{it['rel']}]-->" if it["dir"] == "out" else f"<--[{it['rel']}]--"
            print(
                f"  {it['via']} {arrow} {it['id']} "
                f"[{it['type']} | {it['domain']}] — {it['title']}"
            )
            if it["note"]:
                print(f"      note: {it['note']}")
    return 0


def _format_path_hops(hops: List[Dict[str, str]]) -> List[str]:
    lines: List[str] = []
    for h in hops:
        arrow = f"--[{h['rel']}]-->" if h["dir"] == "forward" else f"<--[{h['rel']}]--"
        note_part = f"  ({h['note']})" if h["note"] else ""
        lines.append(f"  {h['from']} {arrow} {h['to']}{note_part}")
    return lines


def cmd_path(root: Path, args: argparse.Namespace) -> int:
    conn = ensure_db(root)
    try:
        res = shortest_paths(conn, args.src, args.dst)
    finally:
        conn.close()

    if "error" in res:
        print(f"ERROR: {res['error']}", file=sys.stderr)
        return 1

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0

    if args.src == args.dst:
        print(f"Trivial 0-hop path: {args.src}")
        return 0

    if res["directed"] is not None:
        print(f"Shortest directed path ({len(res['directed'])} hops): {args.src} -> {args.dst}")
        for ln in _format_path_hops(res["directed"]):
            print(ln)
    else:
        print(f"No directed path from {args.src} to {args.dst}.")

    if not args.directed:
        if res["undirected"] is not None:
            print(
                f"\nShortest undirected path ({len(res['undirected'])} hops): "
                f"{args.src} <-> {args.dst}"
            )
            for ln in _format_path_hops(res["undirected"]):
                print(ln)
        else:
            print(f"\nNo undirected path between {args.src} and {args.dst}.")
    return 0


def cmd_bridges(root: Path, args: argparse.Namespace) -> int:
    conn = ensure_db(root)
    try:
        res = analyze_bridges(conn, min_nodes=args.min_nodes, max_edges=args.max_edges)
    finally:
        conn.close()

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0

    print(f"Cross-Domain Bridges ({len(res['bridge_edges'])}):")
    if res["bridge_edges"]:
        for e in res["bridge_edges"]:
            sd = e["src_domain"] or "?"
            dd = e["dst_domain"] or "dangling"
            print(f"  {e['src']} ({sd}) --[{e['rel']}]--> {e['dst']} ({dd})")
            if e["note"]:
                print(f"      note: {e['note']}")
    else:
        print("  (none yet)")

    print(
        f"\nStructural Holes (domains with >={res['min_nodes_used']} nodes and "
        f"<={res['max_edges']} connecting edges): {len(res['structural_holes'])}"
    )
    if res["structural_holes"]:
        for h in res["structural_holes"]:
            print(
                f"  {h['domain_a']} ({h['count_a']} nodes) <-> {h['domain_b']} ({h['count_b']} nodes) "
                f"| edges={h['connecting_edges']} | priority={h['priority']:.1f}"
            )
    else:
        print("  (none — add nodes in at least two domains to detect structural holes)")

    if res["unexplored_domains"]:
        print(f"\nUnexplored Domains (0 nodes): {', '.join(res['unexplored_domains'])}")
    return 0


def cmd_gaps(root: Path, args: argparse.Namespace) -> int:
    conn = ensure_db(root)
    try:
        res = analyze_gaps(conn)
    finally:
        conn.close()

    if args.json:
        print(json.dumps(res, indent=2, ensure_ascii=False))
        return 0

    sections = [
        ("Open Hypotheses & Conjectures", res["open_hypotheses"]),
        ("Untested Bridges", res["untested_bridges"]),
        ("Unproven Lemmas & Theorems", res["unproven_lemmas"]),
        ("Dead-Ends & Obstructions (by degree)", res["high_degree_dead_ends"]),
        ("Proven Results Awaiting Lean Formalization", res["unformalized_proven"]),
    ]
    for title, items in sections:
        print(f"\n{title} ({len(items)}):")
        if not items:
            print("  (none)")
            continue
        for it in items:
            deg = it.get("total_degree", it["in_degree"] + it["out_degree"])
            print(
                f"  - {it['id']} [{it.get('type', 'bridge')} | {it['domain']} | {it['status']}] "
                f"(deg:{deg}) — {it['title']}"
            )
    return 0


def cmd_validate(root: Path, args: argparse.Namespace) -> int:
    report = validate_graph(root)
    has_schema_err = len(report["schema_errors"]) > 0
    has_dangling = len(report["dangling_edges"]) > 0
    failed = has_schema_err or (args.strict and has_dangling)

    if args.json:
        print(json.dumps({**report, "strict": args.strict, "passed": not failed}, indent=2))
        return 1 if failed else 0

    print(
        f"Validated {report['node_count']} nodes: "
        f"{report['valid_edge_count']} valid edges, "
        f"{len(report['dangling_edges'])} dangling edges, "
        f"{len(report['orphan_nodes'])} orphan nodes, "
        f"{len(report['schema_errors'])} schema errors."
    )
    if report["schema_errors"]:
        print("\nSchema Errors:")
        for err in report["schema_errors"]:
            print(f"  [ERROR] {err}")
    if report["dangling_edges"]:
        label = "ERROR" if args.strict else "WARN"
        print("\nDangling Edge Targets:")
        for d in report["dangling_edges"]:
            print(f"  [{label}] {d['src']} ({d['rel_path']}) --[{d['rel']}]--> {d['to']} (missing)")
    if report["orphan_nodes"]:
        print("\nOrphan Nodes (0 valid incoming/outgoing edges):")
        for o in report["orphan_nodes"]:
            print(f"  [INFO] {o['id']} ({o['rel_path']}, {o['type']}, {o['domain']})")
    if report["dangling_wikilinks"]:
        print(f"\nUnresolved [[wikilinks]] ({len(report['dangling_wikilinks'])}):")
        for w in report["dangling_wikilinks"][:20]:
            print(f"  [INFO] {w['src']} references [[{w['target']}]]")
        if len(report["dangling_wikilinks"]) > 20:
            print(f"  ... and {len(report['dangling_wikilinks']) - 20} more")

    print("\nValidation: " + ("FAILED" if failed else "PASSED"))
    return 1 if failed else 0


def cmd_stats(root: Path, args: argparse.Namespace) -> int:
    conn = ensure_db(root)
    try:
        st = compute_stats(conn)
    finally:
        conn.close()

    if args.json:
        print(json.dumps(st, indent=2, ensure_ascii=False))
        return 0

    print(
        f"Nodes: {st['node_count']} | Edges: {st['edge_count']} "
        f"({st['resolved_edge_count']} resolved, {st['dangling_edge_count']} dangling) | "
        f"Cross-domain bridges: {st['cross_domain_edge_count']} "
        f"({st['cross_domain_bridge_ratio']:.2%})"
    )
    for label, key in (
        ("By Type", "by_type"),
        ("By Domain", "by_domain"),
        ("By Status", "by_status"),
        ("By Relation", "by_rel"),
    ):
        bucket = st[key]
        summary = ", ".join(f"{k}={v}" for k, v in bucket.items()) if bucket else "(none)"
        print(f"  {label:12s}: {summary}")
    if st["top_hubs"]:
        print("  Top Hubs    :")
        for h in st["top_hubs"]:
            print(
                f"    - {h['id']} (deg={h['total_degree']}, in={h['in_degree']}, out={h['out_degree']}) — {h['title']}"
            )
    return 0


# ---------------------------------------------------------------------------
# Argument Parser
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="kg.py",
        description="Erdos Problem #195 Living Knowledge Graph CLI (zero-dependency SQLite FTS5 + graph engine)",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent,
        help="Path to the KG vault root directory (default: directory containing kg.py)",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # index
    p_index = sub.add_parser("index", help="Parse nodes/**/*.md and rebuild SQLite, graph.json, MOC.md")
    p_index.add_argument("--json", action="store_true", help="Output JSON")

    # query
    p_query = sub.add_parser("query", help="Full-text ranked search across nodes")
    p_query.add_argument("terms", nargs="*", help="Search terms (supports quoted phrases)")
    p_query.add_argument("--type", choices=VALID_TYPES, help="Filter by node type")
    p_query.add_argument("--domain", choices=VALID_DOMAINS, help="Filter by domain")
    p_query.add_argument("--status", choices=VALID_STATUSES, help="Filter by status")
    p_query.add_argument("--limit", type=int, default=20, help="Max results (default: 20)")
    p_query.add_argument("--json", action="store_true", help="Output JSON")

    # show
    p_show = sub.add_parser("show", help="Show full metadata, body, and edges for a node")
    p_show.add_argument("id", help="Node id")
    p_show.add_argument("--json", action="store_true", help="Output JSON")

    # neighbors
    p_nb = sub.add_parser("neighbors", help="BFS graph neighborhood around a node")
    p_nb.add_argument("id", help="Starting node id")
    p_nb.add_argument("--depth", type=int, default=2, help="Max BFS depth (default: 2)")
    p_nb.add_argument("--rel", action="append", help="Filter by edge relation (repeatable or comma-separated)")
    p_nb.add_argument("--direction", choices=("both", "out", "in"), default="both", help="Traversal direction")
    p_nb.add_argument("--json", action="store_true", help="Output JSON")

    # path
    p_path = sub.add_parser("path", help="Shortest directed and undirected path between two nodes")
    p_path.add_argument("src", help="Source node id")
    p_path.add_argument("dst", help="Destination node id")
    p_path.add_argument("--directed", action="store_true", help="Only display directed path")
    p_path.add_argument("--json", action="store_true", help="Output JSON")

    # bridges
    p_br = sub.add_parser("bridges", help="List cross-domain bridges and compute structural holes")
    p_br.add_argument("--min-nodes", type=int, default=2, help="Min nodes per domain for structural holes (default: 2)")
    p_br.add_argument("--max-edges", type=int, default=1, help="Max connecting edges for structural holes (default: 1)")
    p_br.add_argument("--json", action="store_true", help="Output JSON")

    # gaps
    p_gaps = sub.add_parser("gaps", help="Report open hypotheses, untested bridges, unproven lemmas, dead-ends")
    p_gaps.add_argument("--json", action="store_true", help="Output JSON")

    # add-node
    p_add = sub.add_parser("add-node", help="Atomically create a new node Markdown file + re-index")
    p_add.add_argument("--subdir", required=True, help="Subdirectory under nodes/ (e.g. literature, experiments)")
    p_add.add_argument("--id", required=True, help="Unique kebab-case node id")
    p_add.add_argument("--title", required=True, help="Human-readable title")
    p_add.add_argument("--type", required=True, choices=VALID_TYPES, help="Node type")
    p_add.add_argument("--domain", required=True, choices=VALID_DOMAINS, help="Mathematical/computational domain")
    p_add.add_argument("--status", required=True, choices=VALID_STATUSES, help="Epistemic status")
    p_add.add_argument("--confidence", required=True, choices=VALID_CONFIDENCES, help="Confidence level")
    p_add.add_argument("--author", required=True, help="Author/worker name")
    p_add.add_argument("--created", help="Creation date YYYY-MM-DD (default: today)")
    p_add.add_argument("--tags", action="append", help="Comma-separated or repeatable tags")
    p_add.add_argument("--sources", action="append", help="Comma-separated or repeatable source URLs/citations")
    p_add.add_argument("--edge", action="append", help="Edge in format to:rel:note (repeatable)")
    body_group = p_add.add_mutually_exclusive_group(required=True)
    body_group.add_argument("--body", help="Markdown body text")
    body_group.add_argument("--body-file", help="Path to Markdown body file")
    p_add.add_argument("--overwrite", action="store_true", help="Overwrite if same path already exists")

    # add-edge
    p_ae = sub.add_parser("add-edge", help="Atomically append an edge to a node's YAML frontmatter + re-index")
    p_ae.add_argument("--from", dest="src", required=True, help="Source node id")
    p_ae.add_argument("--to", dest="dst", required=True, help="Target node id")
    p_ae.add_argument("--rel", required=True, choices=VALID_RELS, help="Edge relation")
    p_ae.add_argument("--note", required=True, help="Short explanation of the mathematical relationship")
    p_ae.add_argument("--allow-duplicate", action="store_true", help="Allow adding duplicate (from, to, rel)")

    # validate
    p_val = sub.add_parser("validate", help="Validate schema, IDs, enums, dangling links, and orphans")
    p_val.add_argument("--strict", action="store_true", help="Also fail (exit non-zero) on dangling edge targets")
    p_val.add_argument("--json", action="store_true", help="Output JSON")

    # stats
    p_st = sub.add_parser("stats", help="Compact summary of node/edge counts and cross-domain bridge ratio")
    p_st.add_argument("--json", action="store_true", help="Output JSON")

    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    root = args.root.resolve()

    dispatch = {
        "index": cmd_index,
        "query": cmd_query,
        "show": cmd_show,
        "neighbors": cmd_neighbors,
        "path": cmd_path,
        "bridges": cmd_bridges,
        "gaps": cmd_gaps,
        "add-node": cmd_add_node,
        "add-edge": cmd_add_edge,
        "validate": cmd_validate,
        "stats": cmd_stats,
    }
    return dispatch[args.command](root, args)


if __name__ == "__main__":
    sys.exit(main())
