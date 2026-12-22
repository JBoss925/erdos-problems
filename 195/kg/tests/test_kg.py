#!/usr/bin/env python3
"""
Comprehensive unit test suite for 195/kg/kg.py (stdlib unittest, zero dependencies).
Run via: python 195/kg/tests/test_kg.py
"""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Tuple

KG_ROOT = Path(__file__).resolve().parents[1]
if str(KG_ROOT) not in sys.path:
    sys.path.insert(0, str(KG_ROOT))

import kg  # noqa: E402


def run_cli(*argv: str) -> Tuple[int, str, str]:
    """Invoke kg.main(argv) and capture (exit_code, stdout, stderr)."""
    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        try:
            code = kg.main(list(argv))
        except SystemExit as exc:
            code = exc.code if isinstance(exc.code, int) else 1
    return code, out_buf.getvalue(), err_buf.getvalue()


class TestYamlFrontmatterParser(unittest.TestCase):
    def test_parses_full_schema_features(self) -> None:
        raw = (
            "\ufeff---\n"
            "# Leading comment\n"
            "id: p-adic-odometer-bridge\n"
            'title: "2-Adic Odometer: Valuation Triangles & #195" # inline comment\n'
            "type: bridge\n"
            "domain: p-adic\n"
            "status: open\n"
            "confidence: speculative\n"
            "author: research-alg-dyn\n"
            "created: 2026-12-22\n"
            "sources:\n"
            '  - "https://arxiv.org/abs/2609.12780#section2"\n'
            "  - https://www.erdosproblems.com/195\n"
            "tags: [erdos-195, 'p-adic', \"ultrametric, tree\"]\n"
            "edges:\n"
            "  - to: erdos-195-problem\n"
            "    rel: bridges\n"
            '    note: "Maps 4-APs to 2-adic valuation triangles: v_2(2d) > v_2(d)"\n'
            "  - {to: negabinary-order, rel: analogous_to, note: 'Same binary carry tree'}\n"
            "---\n\n"
            "See [[erdos-195-problem]] and [[negabinary-order|Negabinary]] and [[erdos-195-problem#Exact Statement]].\n"
        )
        fm_text, body = kg.split_frontmatter(raw)
        data = kg.parse_yaml_frontmatter(fm_text)

        self.assertEqual(data["id"], "p-adic-odometer-bridge")
        self.assertEqual(data["title"], "2-Adic Odometer: Valuation Triangles & #195")
        self.assertEqual(
            data["sources"],
            [
                "https://arxiv.org/abs/2609.12780#section2",
                "https://www.erdosproblems.com/195",
            ],
        )
        self.assertEqual(data["tags"], ["erdos-195", "p-adic", "ultrametric, tree"])
        self.assertEqual(len(data["edges"]), 2)
        self.assertEqual(data["edges"][0]["to"], "erdos-195-problem")
        self.assertEqual(data["edges"][0]["rel"], "bridges")
        self.assertIn("v_2(2d) > v_2(d)", data["edges"][0]["note"])
        self.assertEqual(data["edges"][1]["to"], "negabinary-order")
        self.assertEqual(data["edges"][1]["rel"], "analogous_to")
        self.assertEqual(data["edges"][1]["note"], "Same binary carry tree")

        wlinks = kg.extract_wikilinks(body)
        self.assertEqual(wlinks, ["erdos-195-problem", "negabinary-order"])

    def test_empty_lists_and_block_scalars(self) -> None:
        raw = (
            "---\n"
            "id: sample-node\n"
            "title: >-\n"
            "  Multi-line folded\n"
            "  title text\n"
            "type: concept\n"
            "domain: order-theory\n"
            "status: open\n"
            "confidence: medium\n"
            "author: tester\n"
            "created: 2026-12-22\n"
            "sources: []\n"
            "tags: []\n"
            "edges: []\n"
            "---\n"
            "Body text.\n"
        )
        fm_text, _ = kg.split_frontmatter(raw)
        data = kg.parse_yaml_frontmatter(fm_text)
        self.assertEqual(data["title"], "Multi-line folded title text")
        self.assertEqual(data["sources"], [])
        self.assertEqual(data["tags"], [])
        self.assertEqual(data["edges"], [])

    def test_append_edge_preserves_body_and_handles_empty_list(self) -> None:
        md = kg.serialize_node_markdown(
            node_id="node-a",
            title="Node A",
            node_type="concept",
            domain="order-theory",
            status="open",
            confidence="high",
            author="tester",
            created="2026-12-22",
            sources=[],
            tags=["alpha"],
            edges=[],
            body="# Heading\n\nPreserve exact math: $a + 2d$.\n",
        )
        e1 = kg.Edge(to="node-b", rel="bridges", note='Contains "quotes": and colons')
        md2 = kg.append_edge_to_markdown(md, e1)
        e2 = kg.Edge(to="node-c", rel="implies", note="Second edge")
        md3 = kg.append_edge_to_markdown(md2, e2)

        fm_text, body = kg.split_frontmatter(md3)
        data = kg.parse_yaml_frontmatter(fm_text)
        self.assertEqual(len(data["edges"]), 2)
        self.assertEqual(data["edges"][0]["to"], "node-b")
        self.assertEqual(data["edges"][0]["note"], 'Contains "quotes": and colons')
        self.assertEqual(data["edges"][1]["to"], "node-c")
        self.assertEqual(body.strip(), "# Heading\n\nPreserve exact math: $a + 2d$.")


class TestKnowledgeGraphEngine(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self._populate_sample_graph()

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _write_node(
        self,
        subdir: str,
        node_id: str,
        title: str,
        node_type: str,
        domain: str,
        status: str,
        confidence: str = "high",
        author: str = "tester",
        tags: list[str] | None = None,
        edges: list[kg.Edge] | None = None,
        body: str = "",
    ) -> Path:
        path = self.root / "nodes" / subdir / f"{node_id}.md"
        content = kg.serialize_node_markdown(
            node_id=node_id,
            title=title,
            node_type=node_type,
            domain=domain,
            status=status,
            confidence=confidence,
            author=author,
            created="2026-12-22",
            sources=["https://example.org/ref"],
            tags=tags or ["erdos-195"],
            edges=edges or [],
            body=body or f"# {title}\n\nBody for {node_id}.\n",
        )
        kg.atomic_write_text(path, content)
        return path

    def _populate_sample_graph(self) -> None:
        # Domain 1: additive-combinatorics (2 nodes)
        self._write_node(
            "core",
            "erdos-195-problem",
            "Erdos Problem 195 Root",
            "problem",
            "additive-combinatorics",
            "open",
            tags=["erdos-195", "monotone-ap"],
            body="Every bijection N -> Z contains a monotone 3-AP; 4-AP is open.",
        )
        self._write_node(
            "literature",
            "degs-1977-lower-bound",
            "DEGS 1977 Lower Bound k >= 3",
            "theorem",
            "additive-combinatorics",
            "proven",
            edges=[
                kg.Edge(
                    to="erdos-195-problem",
                    rel="implies",
                    note="Establishes k >= 3 for all permutations of Z",
                )
            ],
            body="Proof via f(0), f(1), and 2f(1)-f(0) gives monotone 3-AP.",
        )

        # Domain 2: p-adic (2 nodes) — connected to additive-combinatorics
        self._write_node(
            "bridges_alg_dyn",
            "two-adic-valuation-bridge",
            "2-Adic Valuation Triangle Bridge",
            "bridge",
            "p-adic",
            "open",
            confidence="speculative",
            tags=["erdos-195", "p-adic", "ultrametric"],
            edges=[
                kg.Edge(
                    to="erdos-195-problem",
                    rel="bridges",
                    note="Maps 4-AP parity constraints to 2-adic branches",
                )
            ],
            body="In Z_2, v_2(2d) = v_2(d) + 1 creates rigid ultrametric triangles.",
        )
        self._write_node(
            "bridges_alg_dyn",
            "negabinary-colex-hypothesis",
            "Negabinary Colex 4-AP Avoidance Hypothesis",
            "hypothesis",
            "p-adic",
            "conjectured",
            confidence="low",
            edges=[
                kg.Edge(
                    to="two-adic-valuation-bridge",
                    rel="depends_on",
                    note="Uses base -2 carry tree structure",
                )
            ],
            body="Tests whether base -2 colex ordering avoids monotone 4-APs.",
        )

        # Domain 3: spectral-fourier (2 nodes) — 0 edges to p-adic (structural hole!)
        self._write_node(
            "bridges_geom_spec",
            "fourier-prefix-lemma",
            "Prefix Fourier Uniformity Lemma",
            "lemma",
            "spectral-fourier",
            "open",
            confidence="medium",
            edges=[
                kg.Edge(
                    to="erdos-195-problem",
                    rel="inspired_by",
                    note="Roth density increment on finite prefixes",
                )
            ],
            body="Unproven lemma relating prefix Fourier bias to monotone 4-APs.",
        )
        self._write_node(
            "bridges_geom_spec",
            "naive-discrepancy-dead-end",
            "Naive L2 Discrepancy Bound Dead-End",
            "dead-end",
            "spectral-fourier",
            "refuted",
            edges=[
                kg.Edge(
                    to="fourier-prefix-lemma",
                    rel="obstructs",
                    note="L2 energy fails to distinguish 3-AP from monotone 4-AP",
                ),
                kg.Edge(
                    to="erdos-195-problem",
                    rel="obstructs",
                    note="Cannot rule out interleaved rays",
                ),
            ],
            body="Direct L2 Parseval bound is too weak to separate k=3 from k=4.",
        )

    def test_index_stats_graph_json_and_moc(self) -> None:
        code, out, err = run_cli("--root", str(self.root), "index")
        self.assertEqual(code, 0, err)
        self.assertIn("Indexed 6 nodes and 6 edges", out)
        self.assertTrue((self.root / ".kg_index.sqlite").exists())
        self.assertTrue((self.root / "graph.json").exists())
        self.assertTrue((self.root / "MOC.md").exists())

        graph = json.loads((self.root / "graph.json").read_text(encoding="utf-8"))
        self.assertEqual(graph["stats"]["node_count"], 6)
        self.assertEqual(graph["stats"]["edge_count"], 6)
        self.assertEqual(len(graph["nodes"]), 6)

        moc = (self.root / "MOC.md").read_text(encoding="utf-8")
        self.assertIn("[[erdos-195-problem]]", moc)
        self.assertIn("[[two-adic-valuation-bridge]]", moc)
        self.assertIn("## Top Structural Holes", moc)

        code, out, _ = run_cli("--root", str(self.root), "stats", "--json")
        self.assertEqual(code, 0)
        stats = json.loads(out)
        self.assertEqual(stats["node_count"], 6)
        self.assertEqual(stats["by_domain"]["p-adic"], 2)
        self.assertGreater(stats["cross_domain_bridge_ratio"], 0.0)

    def test_query_fts5_and_filters(self) -> None:
        run_cli("--root", str(self.root), "index")

        # Hyphenated term query (must not break FTS5 syntax)
        code, out, err = run_cli("--root", str(self.root), "query", "4-AP", "--json")
        self.assertEqual(code, 0, err)
        rows = json.loads(out)
        ids = [r["id"] for r in rows]
        self.assertIn("erdos-195-problem", ids)
        self.assertIn("negabinary-colex-hypothesis", ids)

        # Filtered query
        code, out, err = run_cli(
            "--root",
            str(self.root),
            "query",
            "ultrametric",
            "--domain",
            "p-adic",
            "--type",
            "bridge",
            "--json",
        )
        self.assertEqual(code, 0, err)
        rows = json.loads(out)
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["id"], "two-adic-valuation-bridge")
        self.assertEqual(rows[0]["in_degree"], 1)
        self.assertEqual(rows[0]["out_degree"], 1)

    def test_show_neighbors_and_path(self) -> None:
        run_cli("--root", str(self.root), "index")

        code, out, _ = run_cli("--root", str(self.root), "show", "two-adic-valuation-bridge", "--json")
        self.assertEqual(code, 0)
        detail = json.loads(out)
        self.assertEqual(len(detail["outgoing_edges"]), 1)
        self.assertEqual(len(detail["incoming_edges"]), 1)

        code, out, _ = run_cli(
            "--root", str(self.root), "neighbors", "erdos-195-problem", "--depth", "2", "--json"
        )
        self.assertEqual(code, 0)
        nb = json.loads(out)
        hop1_ids = {n["id"] for n in nb["layers"]["1"]}
        hop2_ids = {n["id"] for n in nb["layers"]["2"]}
        self.assertIn("two-adic-valuation-bridge", hop1_ids)
        self.assertIn("negabinary-colex-hypothesis", hop2_ids)

        # Path: directed exists from negabinary-colex-hypothesis -> erdos-195-problem (2 hops)
        code, out, _ = run_cli(
            "--root",
            str(self.root),
            "path",
            "negabinary-colex-hypothesis",
            "erdos-195-problem",
            "--json",
        )
        self.assertEqual(code, 0)
        p = json.loads(out)
        self.assertEqual(len(p["directed"]), 2)
        self.assertEqual(p["directed"][0]["rel"], "depends_on")
        self.assertEqual(p["directed"][1]["rel"], "bridges")

        # Reverse path: no directed path, but 2-hop undirected path exists
        code, out, _ = run_cli(
            "--root",
            str(self.root),
            "path",
            "erdos-195-problem",
            "negabinary-colex-hypothesis",
            "--json",
        )
        self.assertEqual(code, 0)
        p2 = json.loads(out)
        self.assertIsNone(p2["directed"])
        self.assertEqual(len(p2["undirected"]), 2)

    def test_bridges_and_structural_holes(self) -> None:
        run_cli("--root", str(self.root), "index")
        code, out, _ = run_cli("--root", str(self.root), "bridges", "--json")
        self.assertEqual(code, 0)
        br = json.loads(out)

        # p-adic <-> spectral-fourier has 2 nodes each and 0 connecting edges!
        holes = {(h["domain_a"], h["domain_b"]): h for h in br["structural_holes"]}
        self.assertIn(("p-adic", "spectral-fourier"), holes)
        self.assertEqual(holes[("p-adic", "spectral-fourier")]["connecting_edges"], 0)
        self.assertEqual(holes[("p-adic", "spectral-fourier")]["priority"], 4.0)

        # Cross-domain edges should include two-adic-valuation-bridge -> erdos-195-problem
        srcs = {e["src"] for e in br["bridge_edges"]}
        self.assertIn("two-adic-valuation-bridge", srcs)
        self.assertIn("fourier-prefix-lemma", srcs)

    def test_gaps_report(self) -> None:
        run_cli("--root", str(self.root), "index")
        code, out, _ = run_cli("--root", str(self.root), "gaps", "--json")
        self.assertEqual(code, 0)
        gaps = json.loads(out)

        self.assertEqual([x["id"] for x in gaps["open_hypotheses"]], ["negabinary-colex-hypothesis"])
        self.assertEqual([x["id"] for x in gaps["untested_bridges"]], ["two-adic-valuation-bridge"])
        self.assertEqual([x["id"] for x in gaps["unproven_lemmas"]], ["fourier-prefix-lemma"])
        self.assertEqual([x["id"] for x in gaps["high_degree_dead_ends"]], ["naive-discrepancy-dead-end"])
        self.assertEqual(gaps["high_degree_dead_ends"][0]["total_degree"], 2)
        self.assertEqual([x["id"] for x in gaps["unformalized_proven"]], ["degs-1977-lower-bound"])

    def test_add_node_collision_and_add_edge(self) -> None:
        run_cli("--root", str(self.root), "index")

        # Add a new experiment testing two-adic-valuation-bridge
        code, out, err = run_cli(
            "--root",
            str(self.root),
            "add-node",
            "--subdir",
            "experiments",
            "--id",
            "negabinary-scan-exp",
            "--title",
            "Negabinary Scan Experiment",
            "--type",
            "experiment",
            "--domain",
            "computation",
            "--status",
            "experimental",
            "--confidence",
            "high",
            "--author",
            "explorer-1",
            "--tags",
            "erdos-195,negabinary",
            "--sources",
            "internal:scan.py",
            "--edge",
            "two-adic-valuation-bridge:tests:Empirically tests 2-adic valuation avoidance",
            "--body",
            "Scanned 100000 integers in negabinary colex order.",
        )
        self.assertEqual(code, 0, err)
        self.assertIn("Added node 'negabinary-scan-exp'", out)
        self.assertTrue((self.root / "nodes" / "experiments" / "negabinary-scan-exp.md").exists())

        # Now two-adic-valuation-bridge should NO LONGER appear in untested_bridges!
        code, out, _ = run_cli("--root", str(self.root), "gaps", "--json")
        self.assertEqual(code, 0)
        gaps = json.loads(out)
        self.assertEqual(gaps["untested_bridges"], [])

        # Collision check: adding same ID in a DIFFERENT subdir must fail
        code, _, err = run_cli(
            "--root",
            str(self.root),
            "add-node",
            "--subdir",
            "literature",
            "--id",
            "negabinary-scan-exp",
            "--title",
            "Duplicate ID",
            "--type",
            "experiment",
            "--domain",
            "computation",
            "--status",
            "open",
            "--confidence",
            "low",
            "--author",
            "explorer-2",
            "--body",
            "Should collide.",
        )
        self.assertNotEqual(code, 0)
        self.assertIn("already exists", err)

        # add-edge: connect negabinary-scan-exp -> fourier-prefix-lemma
        code, out, err = run_cli(
            "--root",
            str(self.root),
            "add-edge",
            "--from",
            "negabinary-scan-exp",
            "--to",
            "fourier-prefix-lemma",
            "--rel",
            "tests",
            "--note",
            "Measures Fourier bias on negabinary prefixes",
        )
        self.assertEqual(code, 0, err)
        self.assertIn("Added edge:", out)

        # Duplicate add-edge should fail cleanly by default
        code, _, err = run_cli(
            "--root",
            str(self.root),
            "add-edge",
            "--from",
            "negabinary-scan-exp",
            "--to",
            "fourier-prefix-lemma",
            "--rel",
            "tests",
            "--note",
            "Duplicate",
        )
        self.assertNotEqual(code, 0)
        self.assertIn("already exists", err)

        # Verify updated edge appears in show
        code, out, _ = run_cli("--root", str(self.root), "show", "negabinary-scan-exp", "--json")
        self.assertEqual(code, 0)
        detail = json.loads(out)
        self.assertEqual(len(detail["outgoing_edges"]), 2)

    def test_validate_dangling_strict_orphans_and_schema_errors(self) -> None:
        # Clean graph passes both normal and --strict
        code, out, _ = run_cli("--root", str(self.root), "validate", "--strict", "--json")
        self.assertEqual(code, 0)
        rep = json.loads(out)
        self.assertTrue(rep["passed"])
        self.assertEqual(rep["schema_errors"], [])
        self.assertEqual(rep["dangling_edges"], [])
        self.assertEqual(rep["orphan_nodes"], [])

        # Add an orphan node with a dangling edge
        self._write_node(
            "experiments",
            "dangling-node",
            "Node With Dangling Edge",
            "experiment",
            "computation",
            "open",
            edges=[kg.Edge(to="nonexistent-target", rel="tests", note="Pending node")],
        )
        # Non-strict passes (dangling is a warning), --strict fails!
        code_norm, out_norm, _ = run_cli("--root", str(self.root), "validate", "--json")
        self.assertEqual(code_norm, 0)
        rep_norm = json.loads(out_norm)
        self.assertEqual(len(rep_norm["dangling_edges"]), 1)
        self.assertEqual(len(rep_norm["orphan_nodes"]), 1)

        code_strict, _, _ = run_cli("--root", str(self.root), "validate", "--strict", "--json")
        self.assertEqual(code_strict, 1)

        # Introduce a schema error (invalid enum) -> fails even without --strict
        bad_path = self.root / "nodes" / "experiments" / "bad-enum.md"
        kg.atomic_write_text(
            bad_path,
            "---\n"
            "id: bad-enum\n"
            'title: "Bad Enum"\n'
            "type: not-a-real-type\n"
            "domain: computation\n"
            "status: open\n"
            "confidence: high\n"
            "author: tester\n"
            "created: 2026-12-22\n"
            "edges: []\n"
            "---\n"
            "Invalid type.\n",
        )
        code_bad, out_bad, _ = run_cli("--root", str(self.root), "validate", "--json")
        self.assertEqual(code_bad, 1)
        rep_bad = json.loads(out_bad)
        self.assertTrue(any("invalid type 'not-a-real-type'" in e for e in rep_bad["schema_errors"]))


if __name__ == "__main__":
    unittest.main(verbosity=2)
