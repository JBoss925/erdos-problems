# Erdős Problem #195 — Living Knowledge Graph

An Obsidian-compatible, zero-dependency Python 3 + SQLite FTS5 knowledge graph for collaborative mathematical research on **Erdős Problem #195**:

> *What is the largest $k$ such that every bijection $f : \mathbb{N} \simeq \mathbb{Z}$ contains a monotone $k$-term arithmetic progression?* (Known: $k \in \{3, 4\}$.)

---

## Quickstart (Windows PowerShell 5.1)

No third-party Python packages are required — `kg.py` uses only the Python 3 standard library (`sqlite3` with FTS5).

```powershell
# 1. Build / refresh the SQLite index, graph.json, and MOC.md
python 195/kg/kg.py index

# 2. Validate all nodes against SCHEMA.md
python 195/kg/kg.py validate
python 195/kg/kg.py validate --strict   # also fail on dangling edge targets

# 3. Inspect graph statistics
python 195/kg/kg.py stats
python 195/kg/kg.py stats --json

# 4. Full-text ranked search (FTS5 BM25) with optional metadata filters
python 195/kg/kg.py query "monotone 4-AP"
python 195/kg/kg.py query "ultrametric" --domain p-adic --type bridge --limit 10

# 5. View a node and its incoming/outgoing edges
python 195/kg/kg.py show erdos-195-problem

# 6. Explore graph neighborhoods and shortest paths
python 195/kg/kg.py neighbors erdos-195-problem --depth 2
python 195/kg/kg.py path src-node-id dst-node-id

# 7. Hunt for Langlands-style cross-domain bridges & structural holes
python 195/kg/kg.py bridges

# 8. Find open research gaps (untested bridges, open hypotheses, unproven lemmas, dead-ends)
python 195/kg/kg.py gaps
```

---

## Modifying the Graph Safely via CLI

Both `add-node` and `add-edge` use cross-process locking and atomic temp-file replacement, followed by automatic re-indexing.

### Add a New Node

```powershell
python 195/kg/kg.py add-node `
  --subdir experiments `
  --id negabinary-4ap-scan `
  --title "Negabinary Colex Ordering 4-AP Scan" `
  --type experiment `
  --domain computation `
  --status experimental `
  --confidence high `
  --author explorer-1 `
  --tags "erdos-195,negabinary,computation" `
  --sources "internal:scripts/scan.py" `
  --edge "erdos-195-problem:tests:Tests whether negabinary colex order avoids monotone 4-APs" `
  --body "Empirical scan of base -2 colexicographic ordering on [-10000, 10000]."
```

You can also pass `--body-file path/to/body.md` instead of `--body`.

### Append an Edge to an Existing Node

```powershell
python 195/kg/kg.py add-edge `
  --from negabinary-4ap-scan `
  --to erdos-195-problem `
  --rel obstructs `
  --note "Finds explicit monotone 4-AP at indices (12, 19, 31, 44)"
```

---

## Opening in Obsidian

1. Open Obsidian and choose **Open folder as vault**.
2. Select `195/kg/`.
3. Pre-configured `.obsidian/app.json` and `.obsidian/graph.json` immediately enable:
   - Wikilink resolution (`[[node-id]]`) across all subdirectories of `nodes/`,
   - Color-coded Graph View grouped by frontmatter `type` (13 distinct colors),
   - Directed arrows and balanced force-directed physics,
   - `MOC.md` as the auto-regenerated Map of Content entry point.

---

## Repository Layout

```text
195/kg/
├── kg.py                 # Zero-dependency CLI + SQLite FTS5 & graph engine
├── SCHEMA.md             # Authoritative frontmatter, enum, and validation spec
├── README.md             # This file
├── MOC.md                # Auto-generated Obsidian Map of Content (by `kg.py index`)
├── graph.json            # Auto-generated lightweight JSON graph snapshot
├── .kg_index.sqlite      # Local SQLite FTS5 index (gitignored)
├── .gitignore            # Ignores .kg_index.sqlite, .kg.lock, __pycache__/
├── .obsidian/
│   ├── app.json          # Obsidian vault settings
│   └── graph.json        # Color-coded graph view & physics
├── nodes/
│   ├── core/             # Central root node (erdos-195-problem.md)
│   ├── literature/       # Classical & 2024–2026 literature nodes
│   ├── bridges_alg_dyn/  # Algebraic, p-adic, dynamical & order-theoretic bridges
│   ├── bridges_geom_spec/# Geometric, Fourier/spectral, probabilistic & topological bridges
│   ├── bridges_comp_game/# Automata/logic, game-theoretic & computational bridges
│   ├── experiments/      # Empirical searches & dead-ends
│   └── lean/             # Lean 4 formalization modules
└── tests/
    └── test_kg.py        # Comprehensive stdlib unittest suite
```

---

## Running Tests

```powershell
python 195/kg/tests/test_kg.py
```
