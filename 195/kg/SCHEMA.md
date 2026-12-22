# Erdős #195 Living Knowledge Graph — Schema Specification

This document is the authoritative schema contract for all nodes in `195/kg/nodes/`.
Every researcher, prover, experimenter, and Lean worker writes Markdown files conforming strictly to this schema so `195/kg/kg.py` can index, validate, search, and analyze structural holes across domains.

---

## 1. File Location & Naming

- All knowledge nodes live under `195/kg/nodes/<subdir>/<id>.md`.
- The filename stem (`<id>`) **MUST** match the frontmatter `id:` field exactly.
- `id` MUST be a unique lowercase kebab-case slug matching `^[a-z0-9][a-z0-9-]*$` (globally unique across all subdirectories).

### Directory Ownership Conventions

| Subdirectory | Purpose |
|---|---|
| `nodes/core/` | Central problem statement & high-level problem structure (`erdos-195-problem.md`) |
| `nodes/literature/` | Published papers, theorems, constructions, obstructions, and recent breakthroughs |
| `nodes/bridges_alg_dyn/` | Cross-domain bridges: $p$-adic/profinite, symbolic dynamics, order theory, group actions |
| `nodes/bridges_geom_spec/` | Cross-domain bridges: geometry, Fourier/spectral analysis, probability, topology |
| `nodes/bridges_comp_game/` | Cross-domain bridges: automata/logic, game theory, SAT/CSP, computational complexity |
| `nodes/experiments/` | Computational experiments, counterexample searches, empirical conjectures, dead-ends |
| `nodes/lean/` | Lean 4 formalization modules and formally verified theorems |

---

## 2. YAML Frontmatter Contract

Every node Markdown file MUST start with a YAML frontmatter block delimited by `---` lines:

```yaml
---
id: unique-kebab-slug
title: "Human Readable Title"
type: problem | theorem | lemma | conjecture | construction | obstruction | paper | concept | bridge | experiment | hypothesis | dead-end | lean-module
domain: additive-combinatorics | order-theory | dynamics | p-adic | geometry | spectral-fourier | automata-logic | game-theory | topology | probability | computation | lean
status: open | proven | formalized | conjectured | experimental | refuted
confidence: high | medium | low | speculative
author: <worker-name>
created: 2026-12-22
sources:
  - "https://..."
tags: [tag1, tag2]
edges:
  - to: target-node-id
    rel: depends_on | implies | reformulates | contradicts | analogous_to | bridges | obstructs | witnesses | formalizes | tests | inspired_by
    note: "Short explanation of the mathematical relationship"
---
```

### Required Fields

| Field | Type | Validation Rule |
|---|---|---|
| `id` | string | Required. Globally unique kebab-case slug (`^[a-z0-9][a-z0-9-]*$`), matching filename stem. |
| `title` | string | Required. Concise, human-readable title (quote if it contains `:`, `#`, or YAML special chars). |
| `type` | enum | Required. One of the 13 valid node types below. |
| `domain` | enum | Required. One of the 12 valid mathematical/computational domains below. |
| `status` | enum | Required. One of the 6 valid epistemic statuses below. |
| `confidence` | enum | Required. One of `high`, `medium`, `low`, `speculative`. |
| `author` | string | Required. Agent or researcher name (non-empty string). |
| `created` | date | Required. ISO date `YYYY-MM-DD`. |

### Optional List Fields (default to `[]` if omitted)

| Field | Type | Validation Rule |
|---|---|---|
| `sources` | list[string] | URLs, arXiv IDs, DOIs, or bibliographic citations. |
| `tags` | list[string] | Inline `[tag1, tag2]` or block list of concise lowercase tags. |
| `edges` | list[object] | Directed typed edges. Each item MUST have `to` (target `id`), `rel` (valid relation enum), and `note` (string explanation). |

---

## 3. Controlled Vocabularies (Enums)

### `type` (13 values)

| Type | Meaning | Obsidian Graph Color |
|---|---|---|
| `problem` | Target open problem or subproblem | Red `#E74C3C` |
| `theorem` | Proven mathematical theorem | Emerald `#2ECC71` |
| `lemma` | Supporting technical lemma or claim | Teal `#1ABC9C` |
| `conjecture` | Formal mathematical conjecture | Gold `#F1C40F` |
| `construction` | Explicit bijection, template, or family of examples | Blue `#3498DB` |
| `obstruction` | Barrier, impossibility result, or no-go theorem | Crimson `#DC3545` |
| `paper` | Literature reference or manuscript | Slate `#95A5A6` |
| `concept` | Mathematical definition, invariant, or framework | Green `#57F287` |
| `bridge` | Langlands-style cross-domain correspondence or functor | Purple `#9B59B6` |
| `experiment` | Computational search, SAT/ILP run, or empirical test | Orange `#E67E22` |
| `hypothesis` | Testable working hypothesis or proof strategy | Pink `#E91E63` |
| `dead-end` | Ruled-out approach or falsified heuristic (kept to prevent rediscovery!) | Gray `#777777` |
| `lean-module` | Formalized Lean 4 file or library module | Magenta `#992D22` |

### `domain` (12 values)

- `additive-combinatorics`
- `order-theory`
- `dynamics`
- `p-adic`
- `geometry`
- `spectral-fourier`
- `automata-logic`
- `game-theory`
- `topology`
- `probability`
- `computation`
- `lean`

### `status` (6 values)

- `open` — unresolved problem, open hypothesis, or unverified bridge
- `proven` — mathematically proven (informally / in literature)
- `formalized` — machine-checked in Lean 4 (zero `sorry`)
- `conjectured` — proposed conjecture supported by heuristics or partial evidence
- `experimental` — backed by empirical/computational data, not yet proven
- `refuted` — disproven by counterexample or obstruction

### `confidence` (4 values)

- `high` — verified directly from primary source, proof, or machine-checked formalization
- `medium` — solid mathematical argument or partial verification, minor details to check
- `low` — heuristic, analogy, or early-stage idea needing rigor
- `speculative` — bold cross-domain conjecture or exploratory Langlands bridge

### `edges[].rel` (11 values)

| Relation | Semantics (`src --[rel]--> dst`) |
|---|---|
| `depends_on` | `src` relies on `dst` as a prerequisite definition, lemma, or tool |
| `implies` | `src` logically entails `dst` |
| `reformulates` | `src` is an equivalent or nearly equivalent restatement of `dst` |
| `contradicts` | `src` refutes or is mutually incompatible with `dst` |
| `analogous_to` | `src` exhibits a structural analogy with `dst` (counts as cross-domain bridge) |
| `bridges` | `src` provides an explicit functorial/structural bridge to `dst` (counts as cross-domain bridge) |
| `obstructs` | `src` blocks a proof approach or rules out a class of constructions in `dst` |
| `witnesses` | `src` gives a concrete construction, example, or bound witnessing `dst` |
| `formalizes` | `src` (typically a `lean-module`) machine-verifies `dst` |
| `tests` | `src` (typically an `experiment`) empirically probes `dst` |
| `inspired_by` | `src` draws methodological inspiration from `dst` |

---

## 4. Markdown Body Guidelines

1. Use Obsidian wikilinks `[[target-node-id]]` inline when referring to other KG nodes so Obsidian's native graph view renders edges alongside structured YAML `edges`.
2. State precise mathematical definitions, theorem statements, constructions, and proof sketches (LaTeX math `$...$` and `$$...$$`).
3. Include an `## Open Questions & Bridge Hooks` section at the end of every substantive node, pinpointing exact bottlenecks where another mathematical domain could intervene.

---

## 5. Validation Rules (`kg.py validate`)

- **Hard Schema Errors** (exit code `1`):
  - Missing or malformed YAML frontmatter
  - Missing required fields or empty required values
  - Invalid `id` slug or filename stem mismatch
  - Duplicate `id` across files
  - Invalid enum value for `type`, `domain`, `status`, `confidence`, or `edges[].rel`
  - Malformed `edges` entries (missing `to`, `rel`, or non-string `note`)
- **Graph Integrity Checks**:
  - **Dangling edges**: explicit `edges[].to` targeting a node `id` not yet present in `nodes/`. Reported as warnings in standard mode and as errors in `--strict` mode.
  - **Orphan nodes**: nodes with zero valid incoming and zero valid outgoing edges. Reported for review so new nodes stay connected to the graph.
