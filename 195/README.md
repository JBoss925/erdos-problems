# Erdős Problem #195 — Living Knowledge Graph, 6-Corridor Langlands Campaign & Lean 4 Formalization

> **Problem Statement ([erdosproblems.com/195](https://www.erdosproblems.com/195)):** What is the largest integer $k$ such that **every** bijection $f : \mathbb{N} \simeq \mathbb{Z}$ (equivalently, every listing of $\mathbb{Z}$ in order type $\omega$) contains a **monotone $k$-term arithmetic progression**?
>
> **Status:** Open — formally bracketed to **$k \in \{3, 4\}$** (and rigorously proven in `Erdos195/UpperBound.lean` matching DeepMind's `FormalConjectures/ErdosProblems/195.lean` `rfl`-identically).

This directory houses a complete, cross-domain mathematical research campaign on Erdős Problem #195 combining:
1. A zero-dependency **Living Knowledge Graph** (`195/kg/`) with **105 nodes**, **505 resolved edges**, **76.24% cross-domain bridge ratio**, SQLite FTS5 BM25 search, and Obsidian graph integration;
2. A **6-Corridor Langlands Experimental Lab** (`195/lab/`) spanning SAT/DRAT/MaxSAT, $D^{(\infty)}$ CEGAR, $p$-adic/automatic orderings, higher-order Fourier/Gowers $U^3$ diagnostics, flag-algebra LP/SDP exact rational certificates, and continuous measure-preserving analogues;
3. A **205-module Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization library** (`195/Erdos195/`, **122,313 LOC**, **1,740 theorems/lemmas** — 835 public, 905 private — **0 `sorry`**, **0 warnings**, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## 1. Living Knowledge Graph (`195/kg/`)

The Knowledge Graph connects primary 1975–2026 literature, cross-domain Langlands bridges, computational experiments, obstructions, and Lean 4 modules across **all 12 mathematical domains** with **0 schema errors, 0 dangling edges, 0 orphans, and 0 zero-edge structural holes**.

| Metric | Value |
|---|---|
| Total Nodes | **105** (`additive-combinatorics`: 20, `computation`: 13, `dynamics`: 13, `lean`: 14, `spectral-fourier`: 10, `order-theory`: 7, `p-adic`: 7, `automata-logic`: 6, `game-theory`: 5, `probability`: 5, `geometry`: 4, `topology`: 1) |
| Total Edges | **505** (505 resolved, 0 dangling; 385 cross-domain = **76.24%**) |
| Node Types | `experiment` (26), `bridge` (23), `theorem` (16), `lean-module` (14), `hypothesis` (8), `obstruction` (6), `concept` (4), `paper` (4), `construction` (3), `problem` (1) |
| Key Maps | [`kg/MOC.md`](kg/MOC.md) (auto-generated Obsidian Map of Content), [`kg/LANGLANDS_MAP.md`](kg/LANGLANDS_MAP.md) (cross-domain strategic synthesis), [`kg/SCHEMA.md`](kg/SCHEMA.md) |

### Quick CLI Commands (Zero External Python Dependencies)

```powershell
# Rebuild SQLite FTS5 index, graph.json, and MOC.md
python 195/kg/kg.py index

# Strict schema + dangling-link + orphan validation
python 195/kg/kg.py validate --strict

# Summary stats, cross-domain bridges/structural holes, and research gaps
python 195/kg/kg.py stats
python 195/kg/kg.py bridges
python 195/kg/kg.py gaps

# Ranked FTS5 search, node inspection, neighborhood BFS, and shortest paths
python 195/kg/kg.py query "monotone 4-AP" --limit 10
python 195/kg/kg.py show erdos-195-problem
python 195/kg/kg.py neighbors erdos-195-problem --depth 2
python 195/kg/kg.py path padic-valuation-triangle-4ap lean-195-continuous

# Run the KG engine unit test suite (10/10 tests)
python 195/kg/tests/test_kg.py
```

Open `195/kg/` directly in **Obsidian** to explore the pre-configured 13-color force-directed knowledge graph (`.obsidian/app.json`, `.obsidian/graph.json`).

---

## 2. The 6-Corridor Langlands Research Campaign (`195/lab/`)

Six parallel experimental & theoretical tracks attacked Erdős #195 from complementary mathematical worlds, cross-pollinating through the Living Knowledge Graph:

| Corridor | Lab Folder | Core Breakthroughs & Verified Results |
|---|---|---|
| **I. Forced-Precedence Digraph $D^{(\infty)}$ & Percolation** | `lab/digraph_percol/` | Edge-witness bijection; Convex-Hull Cycle Localization; 2-Adic Reverse-Monotonicity; exact percolation threshold $n_{\mathrm{crit}}(R) = 2\sqrt{3}\sqrt{R}$ verified to 1%; strict 3-level hierarchy $D^{(1)} \subsetneq D^{(2)} \subsetneq D^{(\infty)}$; Ambient-Halo Delocalization; sound CEGAR (`Ghost-Halo SAT + D^(∞)`) infinite-halo engine. |
| **II. $p$-adic Ultrametrics, Scale-Invariance & Bounded-Ratio** | `lab/padic_automata/` | Automatic Pumping Bound; **branch-free 7-line proof** of bounded-ratio impossibility for all $C < 15/7$ on $\mathbb{Z}$ (plus 6-element $C < 2$ on $\mathbb{N}$, new record $\lambda = 3$ on $\mathbb{N}$ at $N^* = 165$, quadratic law $N^*(C) \approx 10(C-1)^2$ on $\mathbb{Z}$); non-automaticity of $2$-scale-invariant $\omega$-orders; Joint $(2,3)$-scale rigidity ($x \prec -4x$, $2/3$-contraction, $3$-divisible extinction through $M = 55$); $57\times$ 4-AP drop via asynchronous Higman–Thompson $V_3$. |
| **III. Higher-Order Fourier, Gowers $U^3$, Solitons & Torus Thresholds** | `lab/fourier_coset/` | Zero-loss Fourier–Coset Contraction ($q\mu_{\min} \le 1 - |\hat{\alpha}(a/q)|$); Gabor sideband-to-local-coset lifting; Domain-Wall Collision Dichotomy (`W=1` vs `W>=2`) & antiferromagnetic parity domain-wall solitons (`0.487×` random); spontaneous mod-3 condensation vs. Base-3 Cantor Trap & Universal Coset-Barrier No-Go; Connected-Torus 2-Slice Crossover Obstruction; universal proofs of $M_{\mathrm{line}} = 29$, $m_0^{\mathrm{single}}(\mathbb{T}) = 5$, $k_0^{(3),\mathrm{single}}([0,1)) = 5$, and sharp aspect ratio $\rho^* = 2$. |
| **IV. Twin Rays, 4-Stream Ho & Multi-Scale $\Pi^0_1$ SAT/DRAT** | `lab/sat_tworay/` | Inverse-coordinate $\Pi^0_1$ multi-scale cut SAT shattering $T_f(r) \le cr$ on finite windows through $c = 4.25$ (DRAT certificates committed through $c = 3.75$; $c = 4.00, 4.25$ solver-verified UNSAT; Ghost-Halo-3x $R^*(4.25) = 32$) and $1.5\,r\log_2(r+2)$ ($R^* = 24$); coset-averaged minimax `RC2` MaxSAT certifying unconditional $\limsup T_f(r)/r \ge 2.96552$; 6-element deadlock refuting 4-stream Ho interleaving (`25/25` mirror offsets); Twin-Ray extinction through $c = 3.50$ ($T_{\mathbb{Z}} \le 7r$) & zero-SAT 8-element 3-band Twin-Ray No-Go. |
| **V. Affine-Ordered Prefix Flag Algebras & Exact Rational LP/SDP** | `lab/flag_sdp/` | 4-line **Single-Cut 2-Adic Escape Barrier** (exact ceiling `2.0` for single-cut prefix flag algebras); Szemerédi Atom-Annihilation Theorem; zero-float **exact rational ($\mathbb{Q}$) 40-row dual certificate** proving $\limsup T_f(r)/r \ge 3.4708$ via Outward Sign-Pincer 6-APs & Union-Tail Fork-3; coupled multi-template SDP diagnosis (`+0.0432` lift, commuting $(2,3)$-tree diamond, $v_2(z) \bmod 3$ escape). |
| **VI. Continuous Erdős #195, Doubly-Infinite $\omega^* + \omega$ & 2D Shear** | `lab/geom_order/` | **Exact Continuous Erdős #195 Adenwalla Counterpart:** $h(x) = x \oplus \frac{1}{3}$ (base-4 `(1,0,3,2)`) + Staggered Polarity Shells $(R=4, s=2)$ completely refute $k_{\mathrm{cont}} = \infty$ and prove **$3 \le k_{\mathrm{cont}}^{\mathrm{a.e.}}([0,\infty) \to \mathbb{R}) \le 4$** ($k_{\mathrm{cont}}^{\mathrm{everywhere}} \le 14$); **Universal Mixed-Radix & Tree Automorphism Theorem** establishing **$k_{\mathrm{cont}}^{\mathrm{mixed\text{-}radix}}([0,1)) = 4$**; lifting Roma-Shem $\lambda = 2$ impossibility to doubly-infinite $\omega^* + \omega$ ($N_{\mathrm{crit}} = 51$, `6,905` DRAT lines); 4-line purely balanced `(2+2)` twin Ho deadlock. |

---

## 3. Verified Lean 4 Library (`195/Erdos195/`, 205 Modules)

Built on **Lean 4 `v4.35.0` + Mathlib `v4.35.0`** (`lake build`: `3,123 jobs`, **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, **0 `native_decide`**, **0 `set_option`**, all declarations audited strictly on `[propext, Classical.choice, Quot.sound]`):

| Module | LOC | Thm/Lem | Key Machine-Verified Theorems |
|---|---:|---:|---|
| `Erdos195/Statement.lean` | 113 | 2 | Verbatim DeepMind `List.IsAPOfLengthWith`, `List.IsAPOfLength`, `HasMonotoneAP`, `Erdos195Set`, `Erdos195Answer` (`rfl` match) |
| `Erdos195/Basic.lean` | 701 | 29 | Index/rank equivalences, symmetries, `Nat.nth` compression, coset invariance, elementary $k \ge 3$ (`unavoidable_three`), Márquez `Clean`/`Ahead`/`NoCross` necessity, Martini `rankGrowth` |
| `Erdos195/UpperBound.lean` | 1,107 | 49 | Full Adenwalla (2022) 5-AP-free bijection of $\mathbb{Z}$ (`erdos_195_leq_4_bound`, `leq_5_bound`), exact bracket `erdos_195_three_or_four` ($k \in \{3, 4\}$) |
| `Erdos195/TwoRay.lean` | 551 | 25 | Full iff Márquez equivalence `erdos195Answer_three_iff_noCross`, `twinRay_sufficiency`, Inverse-Coordinate Gap-Collapse (`gap_collapse_rankGrowth`) |
| `Erdos195/ForcedDigraph.lean` | 254 | 16 | Closed-3-AP prefix/backward laws, `forced_digraph_acyclic`, `source_peeling_law`, 6-term Pincer 2-Cycle obstruction, finite `ancestorCone` rank bound |
| `Erdos195/LanglandsBridges.lean` | 1,044 | 37 | Coset-Bias Contraction & 3-way equidistribution/blowup dichotomy, Mirsky 2D poset 4-AP-free layers, 2-adic zig-zag & 3-adic selective kill, scale-invariant $3x \prec 2x$ rigidity |
| `Erdos195/Obstructions.lean` | 1,341 | 24 | Sikora Stone-space translation-invariant measure no-go, Rosales Thms 1 & 3, 3-AP-free parity separation, self-contained Van der Waerden + finite monotone-cover obstruction, Automatic Pumping Bound |
| `Erdos195/Phase2Discoveries.lean` | 877 | 17 | Edge-witness bijection, Convex-Hull Cycle Localization, inductive `ForcedClosure` ($D^{(\infty)}$), non-$\omega$ 2-adic Twin Rays, 4-stream & balanced `(2+2)` Ho deadlocks, coset-averaged $\limsup$, Zero-Loss Fourier–Coset Contraction |
| `Erdos195/BoundedRatioAndBase3.lean` | 444 | 8 | Rational $K$-elimination, 6-element zero-SAT proofs for $C < 5/3$ ($\mathbb{Z}$) & $C < 2$ ($\mathbb{N}$), 2-scale non-automaticity, Base-3 Cantor Trap, Universal Base-3 Coset-Barrier No-Go |
| `Erdos195/Joint23AndSharpRatio.lean` | 244 | 6 | Branch-free 7-line refutation of `BoundedRatio f C K` for ALL $C < 15/7$ on $\mathbb{Z}$, Joint $(2,3)$-scale rigidity ($x \prec -4x$), $2/3$-contraction & halo reach |
| [`Erdos195/TailRecord.lean`](Erdos195/TailRecord.lean) | 83 | 2 | Tail inversions and exclusion of $C<1+\sqrt{2}$ with arbitrary additive slack |
| [`RecordReduction.lean`](Erdos195/RecordReduction.lean) | 70 | 1 | Prescribe a positive tail record while eliminating slack |
| [`RecordObstruction.lean`](Erdos195/RecordObstruction.lean) | 268 | 4 | 215 comparisons at record 150 exclude $C<17/5$ |
| [`Record380.lean`](Erdos195/Record380.lean) | 2,214 | 10 | 1,727 comparisons at record 380 exclude $C<71/20$ |
| [`ScaleOverlap.lean`](Erdos195/ScaleOverlap.lean) | 44 | 1 | Ratios of powers in an open interval |
| [`ScaleTransfer.lean`](Erdos195/ScaleTransfer.lean) | 53 | 3 | Propagation through rounded dilations |
| [`IntervalPropagation.lean`](Erdos195/IntervalPropagation.lean) | 87 | 3 | Transfer an interval of rank comparisons to smaller scales |
| [`IntervalObstruction.lean`](Erdos195/IntervalObstruction.lean) | 85 | 2 | Analytic obstruction for $C<(3+\sqrt{17})/2$ |
| [`PositiveRay.lean`](Erdos195/PositiveRay.lean) | 158 | 3 | Positive inputs alone suffice for $C<3$ |
| [`Record60.lean`](Erdos195/Record60.lean) | 20,677 | 43 | 28 case splits exclude $C<4$ |
| [`Record65.lean`](Erdos195/Record65.lean) | 58,259 | 126 | 82 case splits exclude $C<389/97$ |
| [`RecordWindows.lean`](Erdos195/RecordWindows.lean) | 117 | 4 | Half-scale gaps at a common record cut on either ray |
| [`RecordGrids.lean`](Erdos195/RecordGrids.lean) | 72 | 2 | Repeated inversion patterns on affine grids through a record |
| [`CosetRuns.lean`](Erdos195/CosetRuns.lean) | 134 | 3 | Arbitrarily long progressions of inversion pairs in every residue class |
| [`CommonCut.lean`](Erdos195/CommonCut.lean) | 148 | 2 | Two progressions separated by one cut at every sufficiently large scale |
| [`FirstRun.lean`](Erdos195/FirstRun.lean) | 57 | 1 | First completed progression of bounded diameter |
| [`PairCut.lean`](Erdos195/PairCut.lean) | 33 | 2 | Separate subruns of ordered pairs |
| [`GridGeometry.lean`](Erdos195/GridGeometry.lean) | 60 | 3 | Magnitude bounds across nearby grids |
| [`GridRuns.lean`](Erdos195/GridRuns.lean) | 48 | 2 | Nonconstant progressions in grid columns |
| [`GridAlternatives.lean`](Erdos195/GridAlternatives.lean) | 85 | 2 | A failed record comparison or a factor-four inversion |
| [`CutExtraction.lean`](Erdos195/CutExtraction.lean) | 90 | 2 | Replace a constant grid column by the first completed run |
| [`CosetCutTransfer.lean`](Erdos195/CosetCutTransfer.lean) | 93 | 2 | Transfer across signs, translations and prefixes |
| [`FactorFourCut.lean`](Erdos195/FactorFourCut.lean) | 44 | 1 | One cut between two progressions with a factor-four gap |
| [`ParityCut.lean`](Erdos195/ParityCut.lean) | 283 | 11 | Simultaneous additive gaps for even and odd integers |
| [`ParityChildren.lean`](Erdos195/ParityChildren.lean) | 60 | 1 | Simultaneous additive gaps in both children of any coset |
| [`HalfBase.lean`](Erdos195/HalfBase.lean) | 89 | 4 | Record and crossed rank comparisons at factor 3/2 |
| [`ShiftHalf.lean`](Erdos195/ShiftHalf.lean) | 59 | 2 | Missing midpoint with prescribed offset |
| [`HalfLarge.lean`](Erdos195/HalfLarge.lean) | 64 | 1 | Large record jumps via crossed comparisons |
| [`HalfSmall.lean`](Erdos195/HalfSmall.lean) | 98 | 2 | Comparable records and reflections |
| [`HalfWindow.lean`](Erdos195/HalfWindow.lean) | 54 | 1 | A directed rank increase among four missing midpoints |
| [`HalfCut.lean`](Erdos195/HalfCut.lean) | 130 | 2 | Simultaneous 3/2 inversions in both parities |
| [`RootThreshold.lean`](Erdos195/RootThreshold.lean) | 76 | 4 | Integer bounds for the square-root threshold |
| [`RootBinary.lean`](Erdos195/RootBinary.lean) | 26 | 1 | Square-root endpoint as a corollary |
| [`RootChildren.lean`](Erdos195/RootChildren.lean) | 125 | 3 | Real-valued square-root bound in affine copies |
| [`StrongBinary.lean`](Erdos195/StrongBinary.lean) | 22 | 1 | Simultaneous 7/5 inversions as a corollary |
| [`BinaryCut.lean`](Erdos195/BinaryCut.lean) | 23 | 1 | Simultaneous 11/10 inversions in both parities |
| [`Parity156Base.lean`](Erdos195/Parity156Base.lean) | 89 | 4 | Records and crossed comparisons at factor 39/25 |
| [`Parity156Large.lean`](Erdos195/Parity156Large.lean) | 64 | 1 | Large jumps via two shifted midpoints |
| [`Parity156Small.lean`](Erdos195/Parity156Small.lean) | 99 | 2 | Smaller jumps and reflections at factor 39/25 |
| [`Parity156Cut.lean`](Erdos195/Parity156Cut.lean) | 178 | 3 | Two stopping thresholds give simultaneous 39/25 gaps |
| [`LeadSwitch.lean`](Erdos195/LeadSwitch.lean) | 126 | 3 | Changes in the leading parity force cross separation |
| [`PermanentLead.lean`](Erdos195/PermanentLead.lean) | 90 | 1 | Eventual dominance by one parity if separation fails |
| [`ParityCenter.lean`](Erdos195/ParityCenter.lean) | 128 | 4 | The preceding extrema have an exact midpoint (`centers_of_order`) |
| [`ParitySeparation.lean`](Erdos195/ParitySeparation.lean) | 66 | 3 | Span growth and cross separation from recurring adjacent pairs |
| [`FullReflection.lean`](Erdos195/FullReflection.lean) | 83 | 5 | Exact reflection and balanced counts at trailing inversions (`full_reflection_of_order`) |
| [`TrailingInversion.lean`](Erdos195/TrailingInversion.lean) | 25 | 1 | Factor-four inversion in the trailing parity |
| [`SyndeticRuns.lean`](Erdos195/SyndeticRuns.lean) | 153 | 3 | Long runs of one parity in every sufficiently wide rank window |
| [`CrossingGain.lean`](Erdos195/CrossingGain.lean) | 249 | 6 | One subinterval gains a crossing by van der Waerden’s theorem (colored window version) |
| [`CrossingAverage.lean`](Erdos195/CrossingAverage.lean) | 142 | 5 | Repeated subdivision forces large average crossing counts (colored window version) |
| [`RankCost.lean`](Erdos195/RankCost.lean) | 51 | 1 | Interpolation bounds the total number of crossings |
| [`RankVariation.lean`](Erdos195/RankVariation.lean) | 63 | 3 | No linear upper bound for an avoiding rank map with bounded inverse speed |
| [`WideCenter.lean`](Erdos195/WideCenter.lean) | 134 | 3 | Earlier leading extrema arbitrarily large relative to a trailing center |
| [`NearDouble.lean`](Erdos195/NearDouble.lean) | 73 | 2 | Joint sibling separation at every factor below two |
| [`AnchorEscape.lean`](Erdos195/AnchorEscape.lean) | 247 | 6 | Transfer of an earlier rank excludes bad shifted anchors (`anchor_escape`, `anchor_escape_mod`, `MultiModSiblingSeparation`) |
| [`AnnularColors.lean`](Erdos195/AnnularColors.lean) | 78 | 2 | Finite dilation coloring preserving 4-AP avoidance on translated centers |
| [`PathGain.lean`](Erdos195/PathGain.lean) | 112 | 1 | Colored crossing-gain bound forcing a height failure along a path |
| [`ReflectionPath.lean`](Erdos195/ReflectionPath.lean) | 78 | 1 | Maximal reflection-transfer heights on nearby symmetric centers |
| [`ExactDouble.lean`](Erdos195/ExactDouble.lean) | 305 | 5 | Exact factor-two sibling separation (`exact_double`, `parity_or_exact_double`) |
| [`SolidPrefix.lean`](Erdos195/SolidPrefix.lean) | 220 | 3 | Arbitrarily wide solid symmetric leading intervals (`solidBall_expand`, `solid_prefix`) |
| [`RootCrossGap.lean`](Erdos195/RootCrossGap.lean) | 765 | 16 | Cross-parity separation, permanent lead, midpoint rigidity, and reflection below $\sqrt{2}$ |
| [`StrongSolidDouble.lean`](Erdos195/StrongSolidDouble.lean) | 525 | 8 | Multi-modulus exact factor-two separation and solid symmetric prefixes below $\sqrt{2}$ |
| [`LinearCoverCross.lean`](Erdos195/LinearCoverCross.lean) | 214 | 5 | Superlinear cover time under failed cross separation and coset cross separation under linear cover |
| [`RootTrailingDistance.lean`](Erdos195/RootTrailingDistance.lean) | 376 | 9 | Lipschitz trailing rank-distance (constant 16) and syndetic leading blocks below every rational $P/Q<\sqrt{2}$ |
| [`FourBands.lean`](Erdos195/FourBands.lean) | 128 | 4 | Finite 4-AP-free orders on four entire separated bands with row priority 1243 |
| [`FirstAligned.lean`](Erdos195/FirstAligned.lean) | 99 | 1 | First completed run and two still unseen translated runs at a common stride |
| [`ParallelFour.lean`](Erdos195/ParallelFour.lean) | 130 | 2 | Arbitrarily long parallel rows with equal start spacing and complete rank order 1243 |
| [`DenseStride.lean`](Erdos195/DenseStride.lean) | 82 | 1 | Roth's theorem on a dense difference fiber yields a shared three-term stride |
| [`MedianTriples.lean`](Erdos195/MedianTriples.lean) | 158 | 3 | Equally spaced parallel rows with two common cuts and forced fourth comparisons on every affine ray |
| [`FanningRuns.lean`](Erdos195/FanningRuns.lean) | 124 | 1 | Arbitrarily long rows with varying strides and exact progression columns |
| [`RecordStretch.lean`](Erdos195/RecordStretch.lean) | 153 | 3 | Rank cost of at least five thirds of the distance up to logarithmic loss between opposite record types |
| [`TripleSets.lean`](Erdos195/TripleSets.lean) | 80 | 1 | Three sets of linear size in reverse rank order, separated in rank and value |
| [`TripleRuns.lean`](Erdos195/TripleRuns.lean) | 119 | 2 | Three equal-stride progressions in reverse rank order at two common cuts |
| [`Eight.lean`](Erdos195/Eight.lean) | 137 | 3 | Eight-term and ten-term record exclusions on rays |
| [`ColumnTriples.lean`](Erdos195/ColumnTriples.lean) | 64 | 1 | Decreasing triples in all residue classes inside one interval |
| [`ManyInversions.lean`](Erdos195/ManyInversions.lean) | 158 | 3 | Progressions avoiding sparse forbidden pairs and many inversions separated in value and rank |
| [`OverlapCount.lean`](Erdos195/OverlapCount.lean) | 96 | 1 | Rank-distance cost of all same-parity record extensions |
| [`Thirteen.lean`](Erdos195/Thirteen.lean) | 166 | 6 | Sharp finite alternative between increasing four-term progressions and decreasing triples |
| [`RecordOverlap.lean`](Erdos195/RecordOverlap.lean) | 101 | 4 | Cross-cut record exclusions and a point of neither record type on every thirteen-term ray progression |
| [`ExactSpacing.lean`](Erdos195/ExactSpacing.lean) | 203 | 4 | Paired 1243 and 1324 progressions in every class at late cuts and alternating five-term progressions at a common scale |
| [`CommonScale.lean`](Erdos195/CommonScale.lean) | 111 | 2 | One cut and magnitude scale across residue classes, plus compatible odd congruences in the all-gaps case |
| [`OddRefinement.lean`](Erdos195/OddRefinement.lean) | 140 | 4 | Propagation to odd refinements, uniform residue conflicts and simultaneous directed inversions at every late cut |
| [`LeadingPair.lean`](Erdos195/LeadingPair.lean) | 102 | 1 | Large directed inversions at every sufficiently complete proper prefix |
| [`ResidueCenter.lean`](Erdos195/ResidueCenter.lean) | 62 | 1 | Arbitrarily distant symmetric centers in prescribed trailing classes |
| [`ResidueConflict.lean`](Erdos195/ResidueConflict.lean) | 138 | 4 | Incompatibility of gap failures under reflection within and between residue classes |
| [`ReflectedCover.lean`](Erdos195/ReflectedCover.lean) | 165 | 5 | A repeated gap failure in an affine descendant forces arbitrarily large joint gaps in the leading parity |
| [`EverywhereSuperlinear.lean`](Erdos195/EverywhereSuperlinear.lean) | 499 | 15 | Uniform interval rank variation, everywhere superlinear cover divergence, hereditary `FrequentlyLinearRank` coset cross-separation below $\sqrt{2}$, `boundedRatio_linear_cover`, and `master_linear_rank_trichotomy` |
| [`TailParityRigidity.lean`](Erdos195/TailParityRigidity.lean) | 521 | 6 | Two-ray tail parity lock, factor-2 parity dominance, and no compatible 3-AP-free tail completions at balanced covers and wide symmetric trailing centers |
| [`NestedSeparation.lean`](Erdos195/NestedSeparation.lean) | 122 | 4 | Joint separation at parity or in one parity modulo four |
| [`TrailingDistance.lean`](Erdos195/TrailingDistance.lean) | 141 | 4 | Rank distance grows with separation in the trailing parity |
| [`LeadingBlocks.lean`](Erdos195/LeadingBlocks.lean) | 87 | 2 | Arbitrarily long runs of the leading parity |
| [`BinaryChildren.lean`](Erdos195/BinaryChildren.lean) | 217 | 12 | Coset transfer and obstruction to dyadic block orders |
| [`DyadicWindows.lean`](Erdos195/DyadicWindows.lean) | 91 | 3 | Finite bound on deficient digit positions |
| [`JointDigitCuts.lean`](Erdos195/JointDigitCuts.lean) | 68 | 1 | Shared cuts at sufficiently high digit positions |
| [`DyadicBarrier.lean`](Erdos195/DyadicBarrier.lean) | 93 | 4 | Exact odd-modulus criterion for one 5-AP-free listing |
| [`ParallelAnchors.lean`](Erdos195/ParallelAnchors.lean) | 114 | 2 | Progressions of anchors with a common grid step |
| [`ParallelPairs.lean`](Erdos195/ParallelPairs.lean) | 156 | 3 | Parallel inversion pairs with bounded stride |
| [`Annulus.lean`](Erdos195/Annulus.lean) | 65 | 1 | A finite inversion witness avoiding the origin |
| [`AnnularRuns.lean`](Erdos195/AnnularRuns.lean) | 68 | 2 | Uniform bounds for repeated witnesses |
| [`EqualStride.lean`](Erdos195/EqualStride.lean) | 179 | 5 | Equal-stride rank partition by counting disjoint rank intervals |
| [`ScaleCuts.lean`](Erdos195/ScaleCuts.lean) | 82 | 2 | Parallel factor-four cuts at every sufficiently large scale |
| [`ColoredCuts.lean`](Erdos195/ColoredCuts.lean) | 113 | 1 | Combining local cuts with matching coefficients and steps |
| [`ProjectionBound.lean`](Erdos195/ProjectionBound.lean) | 172 | 4 | Reciprocal sum bound for missing projections |
| [`UniformCuts.lean`](Erdos195/UniformCuts.lean) | 160 | 2 | Stabilize rank orders independently of the label count |
| [`PrimeCuts.lean`](Erdos195/PrimeCuts.lean) | 214 | 10 | Simultaneous cuts across all classes of a prime modulus |
| [`JointPrimeCuts.lean`](Erdos195/JointPrimeCuts.lean) | 78 | 2 | One cut and stride for finite selections from a fixed family of primes |
| [`DenseFibers.lean`](Erdos195/DenseFibers.lean) | 159 | 5 | Variance bound for sparse coordinate fibers |
| [`ProductWindows.lean`](Erdos195/ProductWindows.lean) | 84 | 1 | Positive density on both sides of a cut |
| [`ProductDensity.lean`](Erdos195/ProductDensity.lean) | 81 | 3 | Reciprocal bound for prime extensions of a modulus |
| [`ProductChain.lean`](Erdos195/ProductChain.lean) | 56 | 1 | Infinite prime family from extendible moduli |
| [`ProductCuts.lean`](Erdos195/ProductCuts.lean) | 115 | 3 | Common cuts across all classes of finite products |
| [`OddBarrier.lean`](Erdos195/OddBarrier.lean) | 143 | 5 | Odd product cuts in a 5-AP-free listing |
| [`CosetInversions.lean`](Erdos195/CosetInversions.lean) | 57 | 1 | Arbitrarily late inversions in every residue class |
| `Erdos195/FlagBarriersAndTwinNoGo.lean` | 381 | 12 | Single-Cut 2-Adic Escape Barrier (`precEscape R`), Outward Sign-Pincer 6-AP & exact `3/2` density inequality, Finitary Szemerédi Atom-Annihilation, 5-line 3-Band Twin-Ray Obstruction |
| `Erdos195/Continuous.lean` | 4,394 | 117 | Continuous $h(x) = x \oplus \frac{1}{3}$ involution & measure-preservation, `continuous_bitflip_five_ap_free`, `sharp_half_length_wall`, polarity shells ($\le 5$), and Staggered Polarity Shells proving **$k_{\mathrm{cont}}^{\mathrm{a.e.}}([0,\infty) \to \mathbb{R}) \le 4$** (`continuous_staggered_shells_five_ap_free`) |
| `Erdos195/MixedRadix.lean` | 1,178 | 34 | Universal Mixed-Radix 4-AP Theorem (`universal_mixedRadix_four_ap_pos_measure`, `universal_mixedRadix_four_ap`), establishing **$k_{\mathrm{cont}}^{\mathrm{mixed\text{-}radix}}([0,1)) = 4$** |
| `Erdos195/WaveTheorems.lean` | 1,604 | 40 | Gabor Sideband-to-Local-Coset Lifting, Domain-Wall Collision Dichotomy, 2-Adic Reverse-Monotonicity, `ForcedInf`, Sharp Aspect-Ratio $\rho^* = 2$ universal continuous 3-AP theorem, piecewise-continuous permuton bound, and Connected-Torus 2-Slice Crossover Obstruction |
| [`Windows.lean`](Erdos195/Windows.lean) | 119 | 5 | Exact finite feasibility criterion under fixed deadlines |
| [`CoverCost.lean`](Erdos195/CoverCost.lean) | 116 | 4 | Two-radius cover inequality and slope obstruction below 9/4 |
| [`BlockWindows.lean`](Erdos195/BlockWindows.lean) | 132 | 2 | Arbitrary first subset and one sharp deadline in every finite window |
| [`NineTurns.lean`](Erdos195/NineTurns.lean) | 55 | 2 | Nine middle points force a monotone triple under separated ranks |
| [`PairFamily.lean`](Erdos195/PairFamily.lean) | 78 | 1 | Three offsets with distinct third and fourth terms |
| [`TripleScale.lean`](Erdos195/TripleScale.lean) | 96 | 6 | Disjoint counts at successive scales and the 12/5 bound |
| [`PairFive.lean`](Erdos195/PairFive.lean) | 82 | 1 | Five offsets with third-term multiplicity at most two |
| [`FiveCost.lean`](Erdos195/FiveCost.lean) | 96 | 3 | Normalized costs and weighted three-radius inequality |
| [`TwoBandsCost.lean`](Erdos195/TwoBandsCost.lean) | 110 | 2 | Two disjoint bands of exterior fourth terms |
| [`DeadlineCost.lean`](Erdos195/DeadlineCost.lean) | 43 | 3 | Cover slopes below 424/157 and isolated pairs of deadlines |
| [`RecordFan.lean`](Erdos195/RecordFan.lean) | 103 | 3 | Five descending triple patterns shared across progressions of anchors |
| [`Bilateral.lean`](Erdos195/Bilateral.lean) | 137 | 6 | Drops on both sides of a common anchor and the one-sided eleven bound |
| [`NineRays.lean`](Erdos195/NineRays.lean) | 88 | 4 | Reflection and doubling at all sufficiently large steps |
| [`NineSharp.lean`](Erdos195/NineSharp.lean) | 52 | 2 | Finite sharpness witness on the grid from −8 to 8 |
| [`MiddleCycle.lean`](Erdos195/MiddleCycle.lean) | 78 | 4 | Reversed middle comparisons and cycles of doubling steps |
| [`NineRefined.lean`](Erdos195/NineRefined.lean) | 33 | 1 | Ten oriented alternatives in the nine-point middle interval |
| [`ScaleCycle.lean`](Erdos195/ScaleCycle.lean) | 152 | 10 | Three dyadic scales force a bilateral drop and an exact signed cycle exclusion |
| [`DyadicSharp.lean`](Erdos195/DyadicSharp.lean) | 52 | 3 | Kernel-checked two-scale witness on 37 positions |
| [`ScaleRectangle.lean`](Erdos195/ScaleRectangle.lean) | 104 | 4 | Identical rank comparisons across anchors and geometric steps |
| [`GridOffsets.lean`](Erdos195/GridOffsets.lean) | 81 | 2 | Finite Hales-Jewett parameter set and two-column interpolation |
| [`OrderedGrid.lean`](Erdos195/OrderedGrid.lean) | 202 | 5 | Independent column comparisons and bilateral reversals on 73 ordered rows |
| [`AllDrops.lean`](Erdos195/AllDrops.lean) | 77 | 2 | Finite simultaneous descending triples at indices 1,2,4 |
| [`SharedTriples.lean`](Erdos195/SharedTriples.lean) | 82 | 1 | Finite 1243 opening with the same 4,6,9 descent at every signed scale |
| [`RecordScales.lean`](Erdos195/RecordScales.lean) | 109 | 4 | Seven scales through a common record and failure of every fixed triple |
| [`TwoPattern.lean`](Erdos195/TwoPattern.lean) | 146 | 1 | Two triples cover all seven record grids in arbitrary finite windows |
| [`SuccessChanges.lean`](Erdos195/SuccessChanges.lean) | 127 | 4 | Half-step repair and four remaining common triples on successful grids |
| [`TwoAnchors.lean`](Erdos195/TwoAnchors.lean) | 133 | 3 | Ten grids at two fixed anchors force a change even after discarding failed grids |
| `SwitchAnchors.lean` | 150 | 2 | Infinitely many switches on one residue class |
| `SparseSwitch.lean` | 214 | 8 | Repeated two-pattern tests on a sparse domain |
| `RecordProfiles.lean` | 90 | 1 | Unbounded diversity of triple starts through a record |
| `SwitchWord.lean` | 120 | 3 | Shifted windows exclude the sparse pair |
| [`CosetSwitch.lean`](Erdos195/CosetSwitch.lean) | 78 | 2 | Simultaneous period exclusion in arithmetic cosets |
| [`EdgeEscape.lean`](Erdos195/EdgeEscape.lean) | 70 | 2 | Opposite overlaps and exclusion of shared edges |
| [`ShortThirteen.lean`](Erdos195/ShortThirteen.lean) | 52 | 3 | Short gaps and runs of successful windows |
| [`RecordEscape.lean`](Erdos195/RecordEscape.lean) | 71 | 2 | Exclusion of 43 triples at outward records |
| [`PairReflection.lean`](Erdos195/PairReflection.lean) | 132 | 5 | Reflection cycles and forced failures under two-pattern coverage |
| [`InfinitePred.lean`](Erdos195/InfinitePred.lean) | 124 | 6 | Order-type and within-coset equivalences |
| [`BitOrder.lean`](Erdos195/BitOrder.lean) | 109 | 5 | Strict binary order and valuation comparisons |
| [`InfiniteCut.lean`](Erdos195/InfiniteCut.lean) | 118 | 4 | Infinite initial segments with prescribed finite additions |
| [`AdaptiveCut.lean`](Erdos195/AdaptiveCut.lean) | 191 | 8 | Obstruction to changing the global 3-free order at each cut |
| [`ThinRay.lean`](Erdos195/ThinRay.lean) | 123 | 4 | Full parity separation and uniqueness of a finite predecessor set on a 3-free ray |
| [`Remainder.lean`](Erdos195/Remainder.lean) | 173 | 3 | Forced comparisons obstruct 3-free exterior completions |
| [`NestedCuts.lean`](Erdos195/NestedCuts.lean) | 134 | 11 | Coherent exhaustion with infinite predecessor sets in the limit |
| [`MassProfile.lean`](Erdos195/MassProfile.lean) | 92 | 4 | Positive summable weights with an arbitrary fixed factor |
| [`BlockFlux.lean`](Erdos195/BlockFlux.lean) | 63 | 4 | Equivalent common-sign problem on adjacent blocks |
| [`VectorRoute.lean`](Erdos195/VectorRoute.lean) | 158 | 7 | Avoidance in the direct sum over the five-element field and transfer obstruction |
| [`OddInsertion.lean`](Erdos195/OddInsertion.lean) | 126 | 4 | Arbitrary prescribed odd order and odd-step avoidance |
| [`Feedback.lean`](Erdos195/Feedback.lean) | 308 | 21 | Doubling-invariant queue and its signed step-four failure |
| [`ExtraPair.lean`](Erdos195/ExtraPair.lean) | 95 | 2 | Minimal reflection obstruction for a specified seed |
| [`ReflectionCost.lean`](Erdos195/ReflectionCost.lean) | 84 | 2 | Lower bound on the rank gap between reflected centers |
| [`DyadicShell.lean`](Erdos195/DyadicShell.lean) | 121 | 2 | Centered digit restrictions across shells |
| [`ShellOrder.lean`](Erdos195/ShellOrder.lean) | 105 | 4 | Construction of a listing from bounded shells |
| [`StepSpectrum.lean`](Erdos195/StepSpectrum.lean) | 127 | 3 | Necessary condition on forcing step sets and finite cutoff escape |
| [`ShellAnnulus.lean`](Erdos195/ShellAnnulus.lean) | 104 | 2 | Forced lengths within a transition interval |
| [`RouteComparison.lean`](Erdos195/RouteComparison.lean) | 58 | 2 | Consequences for mass profiles and odd reflection |
| [`DisjointSteps.lean`](Erdos195/DisjointSteps.lean) | 84 | 3 | Countably many listings with disjoint bad lengths |
| [`Fusion.lean`](Erdos195/Fusion.lean) | 73 | 2 | Equivalent translated window criterion |
| [`ShellFusion.lean`](Erdos195/ShellFusion.lean) | 167 | 3 | Obstruction to combining shell listings |
| [`Consensus.lean`](Erdos195/Consensus.lean) | 108 | 4 | Near-unanimous votes preserve finite predecessors and fuse complementary listings |
| [`ShellVote.lean`](Erdos195/ShellVote.lean) | 124 | 4 | Distant brackets force dissent among complementary shell voters |
| [`TripleBudget.lean`](Erdos195/TripleBudget.lean) | 171 | 5 | Arbitrary deadlines force triples in disjoint intervals |
| [`ChildReflection.lean`](Erdos195/ChildReflection.lean) | 156 | 5 | Reflection bounds child symmetry and forces triples of step 2 modulo 4 |
| [`ReflectionVote.lean`](Erdos195/ReflectionVote.lean) | 56 | 2 | Transfer reflection and synchronize triple centers across voters |
| [`ExactVote.lean`](Erdos195/ExactVote.lean) | 168 | 6 | Exact progression voting and an obstruction for mixed electorates with translated shell tails |
| [`ReverseChild.lean`](Erdos195/ReverseChild.lean) | 156 | 6 | Unrestricted missing odd blocks and jumps between consecutive even markers |
| [`BeyondShell.lean`](Erdos195/BeyondShell.lean) | 144 | 6 | Uniqueness of parity symmetry and complementary voters agreeing on any finite window |
| [`RadialPair.lean`](Erdos195/RadialPair.lean) | 216 | 6 | Two listings with identical radial cuts and opposite directions of every bad middle step |
| [`BlockCross.lean`](Erdos195/BlockCross.lean) | 86 | 3 | Overlapping odd records force a common crossing beyond four times the initial record |
| [`BlockOverlap.lean`](Erdos195/BlockOverlap.lean) | 66 | 2 | One crossing delays all missing blocks along a finite chain |
| [`BandForce.lean`](Erdos195/BandForce.lean) | 87 | 3 | A single positive cut forces linearly many disagreement gaps |
| [`BandTriple.lean`](Erdos195/BandTriple.lean) | 75 | 2 | Eight-point grids force monotone triples inside a band |
| [`BandInteraction.lean`](Erdos195/BandInteraction.lean) | 65 | 2 | Two inward progressions and one outward progression force dissent for either digit priority |
| [`NoRadialMerge.lean`](Erdos195/NoRadialMerge.lean) | 71 | 1 | Arbitrarily distant unanimous comparisons must be reversed |
| [`BandExtend.lean`](Erdos195/BandExtend.lean) | 156 | 5 | Adjacent-band compatibility and splicing criterion |
| [`BandJoint.lean`](Erdos195/BandJoint.lean) | 94 | 3 | Transfer of three grid thresholds to radial cuts with slack |
| [`ThreeBandGrid.lean`](Erdos195/ThreeBandGrid.lean) | 1564 | 271 | Explicit rank comparisons ruling out the 3, 14, 70 thresholds |
| [`RadialObstruction.lean`](Erdos195/RadialObstruction.lean) | 55 | 5 | Three cuts with slack and impossibility of an infinite compatible path |
| [`TwoBandGrid.lean`](Erdos195/TwoBandGrid.lean) | 2277 | 229 | Two-cut certificate using only local comparisons at 7 and 31 |
| [`TwoCutObstruction.lean`](Erdos195/TwoCutObstruction.lean) | 72 | 4 | Affine inversions and a forbidden interval of radial cut ratios |
| `Erdos195.lean` | 244 | 0 | Root umbrella module re-exporting all 205 verified submodules |
| **Total** | **122,313** | **1,740** | **835 public / 905 private; zero `sorry`, zero warnings, strictly standard axioms** |

### Alternative approaches

[Disjoint bad lengths and the obstruction to combining listings](kg/nodes/lean/lean-195-step-spectrum.md)
connects the shell construction to the earlier analytic, reflection and
deadline results. For any finite menu of odd parts at each valuation,
one listing avoids all selected steps simultaneously. A countable family
can even have pairwise disjoint sets of bad lengths. The shell family
fails the common budget test for combining these listings.

A second way to combine listings uses five voters. If four agree on each
pair and no two share a bad length, their vote gives an avoiding listing.
The shell family cannot supply these voters. In a general vote with three
reflecting voters, at least three voters must share a triple with a center
arbitrarily late in every listing. The fourth comparison remains open.

It suffices to separate exact signed progressions. Complementary voters
can agree unanimously on any one prescribed finite window, with ranks
of zero growing without bound. Four translated shell tails among five
voters already force a monotone 4-AP in any four-of-five consensus,
regardless of complementarity.

[Three changes of setting](kg/nodes/lean/lean-195-alternative-routes.md)
compares the finite-field construction, a summable-mass reformulation
and a doubling-invariant queue. The queue lists every integer and blocks
all progressions crossing 2-adic valuation classes. It admits a signed
copy of $(1,5,9,13)$, so it does not settle the problem.

[Two complementary listings](Erdos195/RadialPair.lean) finish exactly the same
sets of integers at each positive power of five. In the first, every
monotone 4-AP moves inward in absolute value at its middle step. In the
second every such step moves outward. Each listing contains a 4-AP.
[The merge obstruction](Erdos195/NoRadialMerge.lean) shows that every
avoiding listing must reverse unanimous comparisons arbitrarily far
out on the positive ray. Its proof combines two inward progressions
with an outward one.

**The common cuts alone force a 4-AP.** At a complete cut of radius B
around a, every point with |x−a| < B precedes every point with |x−a| ≥ B.
[Two such cuts](Erdos195/TwoCutObstruction.lean) at B and 5B suffice for
any integer B > 180, regardless of the orders inside the bands.
Thus no infinite sequence of [compatible adjacent orders](Erdos195/BandExtend.lean)
exists for the power-five bands. The proof uses explicit rank comparisons
checked by Lean. The argument does not require the extra voting hypotheses.

### What unrestricted avoidance would force

**Inversions on every affine grid.** For any integers a and nonzero h,
write p(i) for the rank of a+ih. The [two-cut certificate](Erdos195/TwoBandGrid.lean)
forces some p(y) < p(x) with either |x| ≤ 6 and 7 ≤ |y| ≤ 30, or
7 ≤ |x| ≤ 30 and 31 ≤ |y| ≤ 66. The offending comparison may vary with
the center and stride.

**Synchronizing missing blocks.** [Finite chains](Erdos195/BlockOverlap.lean)
near the ratio 3/2 delay entire intervals through one common crossing.
[Odd records](Erdos195/BlockCross.lean) near that ratio force a reflected
copy beyond four times the first record. Both proofs require only outward
closure, which the first complementary listing satisfies. Ruling out
every listing requires additional information.

**Missing blocks or jumps.** [The odd block theorem](Erdos195/ReverseChild.lean)
applies without reflection. At arbitrarily late consecutive even entries,
a long block of odds is still missing at the first entry. Either the block
lies deep inside the span of earlier odds or a new odd value extends the
right edge by an arbitrarily large amount before the second even entry.

**One cut and stride across multiple prime moduli.** Assume a listing
$f$ avoids monotone 4-APs. [`joint_prime_cuts`](Erdos195/JointPrimeCuts.lean)
gives a fixed set $P$ of primes such that

$$\sum_{p\in P}\frac1p=\infty,\qquad \sum_{p\notin P}\frac1p<\infty.$$

Choose any nonempty finite $S\subset P$, length $k\ge1$, prefix bound $N$,
and integer $K$. There is a single rank cut $n$ and a single positive stride
$d$ divisible by every prime in $S$. For each $p\in S$, every residue class
modulo $p$ contains an outer and an inner $k$-term progression of stride $d$.
For that prime, every outer point $v$ and every inner point $u$, even from
different classes, satisfy

$$N<f^{-1}(v)\le n<f^{-1}(u),\qquad |v|>4|u|+K.$$

The family $P$ may depend on the listing. It is fixed before choosing
$S,k,N,K$. A [proof outline](kg/nodes/lean/lean-195-joint-prime-cuts.md)
explains the finite grid, rank partition, and projection count.

**All classes of a product.** [`product_cuts`](Erdos195/ProductCuts.lean)
gives a fixed infinite prime set $P'$ such that for every finite
$S\subset P'$ the same inequalities hold across all residue classes
modulo $q=\prod_{p\in S}p$. For example, choosing two primes gives
every pair of residues simultaneously, with one cut and one stride
for the entire grid. The cut and stride may depend on $S,k,N,K$.

At each admissible modulus, the larger primes that fail to extend it
have summable reciprocals. The exceptional set can change at each step,
so the proof gives no reciprocal divergence guarantee for $P'$ and
does not force any particular prime such as 2.

**The two children of any residue class.** Fix $m\ne 0$, a class $r$
modulo $m$, and natural numbers $N,K$. [`parity156_binary_coset_children`](Erdos195/BinaryChildren.lean)
gives a common cut $n$. Each of $r,r+m$ modulo $2m$ contains a pair
$x,y$ satisfying

$$N<f^{-1}(x)\le n<f^{-1}(y),\qquad 25|x|>39|y|+K.$$

The magnitude comparison is within each pair. The [parity proof](Erdos195/Parity156Cut.lean)
uses four missing points near a record’s midpoint. Avoidance forces a
rank increase in a prescribed direction among those points, allowing
two reflections to exceed the previous maximum.

If consecutive rank blocks
group the two children separately in either order, both inversions cannot
stay within their blocks. Thus for $m=2^s$, a listing that also obeys
$25|x|\le39|y|+K$ across different blocks within either child must
contain a monotone 4-AP (`parity156_monotone_four_of_dyadic_blocks`).

**Comparisons across parities.** Suppose adjacent even-even pairs and
adjacent odd-odd pairs both occur arbitrarily late in the listing.
Then [`cross_gap_of_recurring_pairs`](Erdos195/ParitySeparation.lean)
gives one cut with two outer points $a,b$ of opposite parity after
the prescribed prefix and two later points $x,y$ of opposite parity,
with arbitrary natural slack $K$ and

$$10\min(|a|,|b|)>11\max(|x|,|y|)+K.$$

If this fails for some prefix and slack, one parity eventually holds
all magnitude records. Before each sufficiently large value $b$ of
the other parity, the minimum and maximum earlier values of the
leading parity [have midpoint exactly $b$](Erdos195/ParityCenter.lean).
In particular, between two such trailing values a new leading extreme
must occur. The [proof outline](kg/nodes/lean/lean-195-joint-prime-cuts.md)
explains the remaining case.

**Unconditional two-level alternative.** [`strong_parity_or_exact_double_mod`](Erdos195/StrongSolidDouble.lean)
proves that under 4-AP avoidance, for every rational $P/Q < \sqrt{2}$ (`P^2 < 2 Q^2`),
at least one of the following holds (generalizing [`parity_or_exact_double`](Erdos195/ExactDouble.lean)
at $11/10$ and modulus $4$).

* Every prefix and slack admit a joint cross-parity cut (`WeightedCrossGap`)
  with $P\max(|x|,|y|)+K < Q\min(|a|,|b|)$.
* There is one fixed parity such that for every $m\ge1$, prefix, and slack $K$,
  one cut supplies outer points in both modulo-four classes of that parity
  and late inner points in **every** residue class modulo $2m$ of that parity,
  all satisfying $\min(|u|,|v|)>2\max(|z|)+K$.

If the first alternative fails at any $P/Q<\sqrt{2}$, [full reflection](Erdos195/RootCrossGap.lean)
holds at the late end of sufficiently large factor-four inversions in
the trailing parity, [solid symmetric leading prefixes](Erdos195/StrongSolidDouble.lean)
precede arbitrarily late symmetric trailing centers (`strong_solid_prefix`:
every leading integer $x$ with $|x|\le C|b|+T$ precedes $b$), and counting
those points forces [superlinear cover time](Erdos195/LinearCoverCross.lean)
(`superlinear_cover_of_no_crossGap`: $\forall C,D,\exists r, Cr+D<\operatorname{rankGrowth}f\,r$).
Contrapositively, under any linear cover-time bound $\operatorname{rankGrowth}f\,r\le Cr+D$
(which is hereditary on every affine coset by `coset_linear_cover`),
every affine coset $m\mathbb{Z}+r$ ($m\ne0$) unconditionally exhibits joint
cross-child separation at every rational $P/Q<\sqrt{2}$
(`linear_cover_forces_coset_crossGap`).

**Everywhere superlinear cover, hereditary `liminf`, and tail parity rigidity.**
Lifting Lipschitz trailing rank-distance (constant $16$) and syndetic
leading blocks to every $P/Q<\sqrt{2}$ ([`RootTrailingDistance.lean`](Erdos195/RootTrailingDistance.lean))
lets [`EverywhereSuperlinear.lean`](Erdos195/EverywhereSuperlinear.lean)
upgrade the superlinear cover-time obstruction to **everywhere divergence**
($\forall C,\exists R_0,\forall r\ge R_0, Cr<\operatorname{rankGrowth} f\,r$,
uniformly on all sufficiently long late positive intervals via
`rank_variation_uniform`). Thus even `FrequentlyLinearRank f C` (finite
`liminf` linear rank) — which is hereditary on every affine coset
(`frequentlyLinearRank_coset`) — forces joint cross-child separation below
$\sqrt{2}$ in every affine coset $m\mathbb{Z}+r$
(`frequentlyLinearRank_forces_coset_crossGap`), upgrading the three-way
dichotomy to `master_linear_rank_trichotomy`; bounded-ratio listings likewise
obey `boundedRatio_linear_cover` and `boundedRatio_forces_coset_crossGap`.
Separately, [`TailParityRigidity.lean`](Erdos195/TailParityRigidity.lean)
proves `threeAPFree_two_ray_parity_lock`,
`threeAPFree_tail_forced_parity_dominance`, and impossibility of compatible
3-AP-free linear tail completions both at balanced covers
(`no_threeAPFree_tail_of_balanced_cover`) and at arbitrarily late wide
symmetric trailing centers (`no_threeAPFree_tail_at_wide_centers`).

**Reflection and cover time in the leading parity.**
Suppose a putative 4-AP-free listing misses a joint parity gap at some
rational factor below $\sqrt{2}$. In one fixed parity, write the induced
listing in coordinates $2z+a$ as $g$. Then either $g$ has joint gaps of
every integer factor beyond every prefix and additive slack, or
$\liminf_{r\to\infty}\operatorname{rankGrowth}(g,r)/r$ is finite
(`reflected_cover_dichotomy`). In the latter case every affine restriction
of $g$ has all joint gaps below $\sqrt{2}$. Thus a second failure anywhere
inside this parity forces unbounded factors in $g$
(`repeated_failure_forces_unbounded_gaps`).

At a sufficiently wide symmetric prefix, reflection sends $z$ to $d-z$
with $d$ odd. Let $r+1$ be the least omitted magnitude. Both an omitted
point and its reflection are late, with magnitudes at most $3r$. If a
factor $A$ gap fails in $g$, every earlier point has magnitude at most
$(3A+2)r$, since a larger point and its reflection would supply the early
pair. Counting these points gives a linear cover bound along unbounded
radii. This leaves open whether either alternative forces a monotone 4-AP.

**Which residue classes can fail together?**
Call a class failing if its induced listing misses some joint parity gap
below $\sqrt{2}$ for some prefix and additive slack. If the root fails,
`residue_failure_conflict` selects one parity $a$ with the following
properties for each $m>0$ and classes $2m\mathbb Z+r$ with $r\equiv a\pmod2$.

- For odd $m$, no such class fails.
- For even $m$, all failing classes at this modulus agree modulo four.
  In particular, at least one of the two classes modulo four inside $a$
  realizes every gap below $\sqrt{2}$.

The key is timing. In a failing restriction, `leading_pair` produces
an arbitrarily large inversion from a fixed parity to the other at **every**
sufficiently complete proper prefix. By `residue_center` we can choose
a symmetric prefix with a prescribed trailing center modulo $2m$.
Reflection then sends this inversion to a pair that the second failing
restriction must order in reverse. For odd $m$ one can reflect the class
into itself. This rules out the indicated combinations of failures,
leaving both isolated failures and the case of no failures unresolved.

**Odd refinements and simultaneous cuts.**
A missing gap propagates at the same ratio to every odd-index refinement,
with possibly different prefix and slack (`odd_refinement_miss`). Thus two
failures at moduli $4du$ and $4dv$, with $u,v$ positive and odd, can be
compared at $4duv$. Under root failure the selected parity has just one
possible side modulo four for all failures at fixed $d>0$, independently
of the odd multiplier (`uniform_residue_conflict`).

More strongly, if a joint gap below $\sqrt{2}$ fails in a 4-AP-free
listing, there is a single parity $a$ with the following property.
Fix any factor $C\in\mathbb N$ and any finite family of odd-modulus
residue classes. At **every sufficiently late cut** $n$, each class
contains $z,x$ with $f^{-1}(z)\le n<f^{-1}(x)$, $|z|>C|x|$,
$z\equiv a\pmod2$ and $x\not\equiv a\pmod2$
(`simultaneous_odd_inversions`). The cut and direction are common.
The witnesses and their magnitudes may vary by class. These are
one-direction inversions, so this does not supply the two early
parities required for a joint gap.

**One magnitude scale across all classes.**
Under a failed root gap below $\sqrt{2}$, `common_scale_cut` gives one
parity $a$ and, for any positive $m,C$, slack $H$ and prefix $M$, a
cut $n>M$ and scale $R>H$ with the following properties.

- Every integer of parity $a$ through magnitude $CR+H+2m$ is present.
  Each such class modulo $2m$ has a witness of rank in $(M,n]$ in the
  same interval $(CR+H,CR+H+2m]$.
- Each opposite class modulo $2m$ has a center $b$ of rank above $n$
  with $R/3180000\le |b|\le R$. The leading prefix just before each
  center is symmetric about that center.

The stride version of the annular coloring lets the path argument run
in each residue class with the same scale parameters
(`uniform_solid_centers`). Taking the last rank in the common leading
interval gives the cut. The theorem gives arbitrarily late such cuts,
whereas the earlier directed inversion theorem applies at every late cut.

If all affine restrictions realize every gap below $\sqrt{2}$,
`all_gaps_with_odd_congruence` keeps the two children of $m\mathbb Z+r$
and puts all four witnesses in $r\pmod d$ for any odd $d$.
This allows simultaneous compatible congruences by taking a common
odd multiple. Different choices of $r$ may still require different cuts.
Neither result forces the four witnesses to form an arithmetic progression.

**Exact spacing and forced rank reversals.**
Fix a modulus bound $B$ and an anchor count $W+1$. At every sufficiently
late cut of a putative 4-AP-free listing, take any class modulo
$1\le m\le B$. Let $z$ have largest seen magnitude in the class and
$x$ have smallest unseen magnitude. For the witnesses chosen by
`simultaneous_paired_progressions`, every anchor
$p=(x\bmod 3m)+3mi$, $0\le i\le W$, gives two exact progressions
in that class. Their relative ranks in the displayed order are

| Progression | Relative ranks | Points seen |
|---|---|---|
| $p,z,2z-p,3z-2p$ | $1,2,4,3$ | First two |
| $p,p+e,p+2e,x$ with $e=(x-p)/3$ | $1,3,2,4$ | First three |

The outer progression extends beyond the largest seen magnitude.
The two interior points of the inner progression lie below the smallest
unseen magnitude. The anchors precede all these points for sufficiently
late cuts, so avoiding a monotone 4-AP forces the two indicated reversals.
When a joint gap occurs arbitrarily late with arbitrary slack,
`paired_progressions_at_gap` retains its factor and requested slack
using these extremal witnesses on both sides of the parity split.

Under a failed gap below $\sqrt{2}$, `alternating_five_at_common_scale`
instead realizes $b-d,b,b+d,b+2d,b+3d$ across one cut, with $b$ and
$b+2d$ unseen and the other three seen. Every trailing class of $b$
modulo $4m$ supports every odd step class modulo $2m$ at that cut.
These rank patterns remain compatible with avoidance.

**Overlaps across cuts and a sharp finite alternative.**
An outward record $z$ precedes all points farther out on its ray.
A cover record $x$ follows every point of strictly smaller magnitude.
For records on the same ray with $x=z+2d$ farther out, the ranks of
$z,z+d,x$ increase. Avoidance forces both extensions $z-d$ and $x+d$
strictly between the two record ranks. If the listing has covered
$[-A,A]$ by the rank of $z$ and stays inside $[-B,B]$ before $x$, then
`record_overlap_bounds` gives
$2A<|3z-x|$, $|3x-z|\le 2B$, and a rank difference of at least four.
Thus every sufficiently distant outward record excludes same-parity
cover records in any prescribed fixed window about $3z$
(`no_cover_record_near_triple`).

For any ordering of thirteen positions, `thirteen_alternative` gives
either an increasing four-term progression of positions or a decreasing
three-term subsequence. Indeed, label each position by whether it has
a smaller rank later. Without a decreasing triple, every descent goes
from label one to zero. The finite binary check forces four equally
spaced positions with nondecreasing labels. The twelve-point ordering
$7,0,8,1,9,10,2,3,11,4,5,6$ avoids both patterns
(`twelve_point_example`). Both finite checks use kernel reduction.

Consequently, in a 4-AP-free listing every thirteen-term progression
along a ray has an interior point of neither record type
(`nonrecord_on_thirteen`). The descending triple need not be equally
spaced. These constraints do not yet force a forbidden overlap.

**Shorter record obstructions and many simultaneous inversions.**
For outward progressions starting at $a$ with step $d$ and
$2|a|>3|d|$, eight positions suffice to force a point of neither record
type (`nonrecord_on_eight`). Three equally spaced outward records
extend by one term to the right. Three cover records extend to the
left under the distance hypothesis. A binary check shows that avoiding
both triples forces two outward records followed by two cover records
on four equally spaced positions. All three configurations give an
increasing 4-AP. Starting two steps later yields `nonrecord_on_ten`
on either ray, even from zero.

For positive-ray records $0\le z<x$ of outward and cover type respectively,
`record_overlap_count` lower-bounds their rank difference by $x-z$
plus the number of cover records in $(z,x]$ matching the parity of $z$
and outward records in $[z,x)$ matching the parity of $x$. The two
sets of extensions occupy distinct extra ranks outside the value interval.

The sharp thirteen-position alternative also forces inversions throughout
each interval. In $13D$ consecutive values, `column_triples` finds one
decreasing triple per residue modulo $D$. In $36D$ consecutive values,
when $D>1014H$, more than $H$ distinct middle points each have more than
$H$ larger predecessors and more than $H$ smaller successors at value
distance at least $D$ inside the interval. Thus each middle point can
also achieve rank gaps greater than $H$ on both sides
(`separated_inversion_triples`). The proof counts thirteen-term
progressions avoiding prescribed sparse sets of neighbors. It does
not show that two extremal records must overlap in a forbidden way.

**Rank cost and synchronized decreasing triples.**
For a positive-ray outward record $z$ and cover record $x>z$, put
$g=x-z$. For any natural $k$ with $\lfloor(g-1)/2\rfloor<4^k$,
`record_rank_stretch` gives
$3(f^{-1}(x)-f^{-1}(z))\ge 5g-2k-4$.
This holds even with no intermediate records. For each selected
$0<i<g/2$, test the four-term progressions of step $g-i$ with $z$
second and with $x$ third. Each test forces an exterior point between
the record ranks. Selecting indices with no pair $i,2i$ prevents
double-counting. Odd indices together with four times a recursively
selected set give the logarithmic correction.

Two complementary forms of synchronization hold in any putative avoider.

- For $D>36504H$, every interval of $72D$ integers contains three sets
  $X<Y<Z$ of more than $H$ points each. Every choice $x,y,z$ from the
  respective sets has value gaps at least $D$ and ranks in reverse order
  with gaps greater than $H$ (`dense_triple_inversions`). Group the
  middle points into intervals of width $D$ and use the first and last
  ranks in a large group to choose the two outside sets.
- For fixed positive $k$ and all sufficiently large $D$, every interval
  of $25D$ integers contains three $k$-term progressions of the same
  positive step, at least $D$ apart. All points of the right progression
  precede all points of the middle one, which precede all points of the
  left one (`triple_inversion_runs`). The common step is internal to
  each progression. Their starting points need not be equally spaced.

The rank cost is conditional on the two records. Neither synchronization
theorem provides records violating that cost.

**Equal spacing and the fourth row.**
For any hypothetical avoider, `aligned_three_rows` works after every
prefix on every affine ray $x\mapsto qx+r$ with $q\ne0$. In ray
coordinates there are positive $a,d,s$ with $d>3s+N$ and four rows
$a+jd+is$ for $0\le j\le3$, $0\le i\le2$. Two common rank cuts
separate the first three rows in increasing order. In each column the
fourth point must precede the third. Taking $q<0$ gives the corresponding
reverse ordering in increasing spatial coordinates.

All nine choices of middle entries $B=a+d+is$, $C=a+2d+js$ give
increasing triples $2B-C,B,C$. Their extensions $2C-B$ must follow
the first cut and precede $C$. This does not order the entire fourth
row relative to the third.

The proof minimizes a median rank among distant blocks of width $W$,
then compares the blocks starting at $t$ and $2t$. At least half of
each block participates, and the first terms stay in a bounded window.
A dense difference fiber and Mathlib's Roth theorem give two
three-term progressions with the same stride (`dense_stride`).
The reduction `aligned_rows_of_dense_stride` also works at general
length given the corresponding finite density assertion. Independently,
`fanning_runs` gives arbitrarily many columns with equally spaced
starts and respective row steps $2-v,1,v,2v-1$ for $v\ge3$.
The last comparison in each column still prevents monotonicity.

**Four parallel rows of arbitrary length.**
The length restriction in the preceding argument can be removed.
For every $k>0$, prefix $N$, and ray $x\mapsto qx+r$ with $q\ne0$,
`parallel_four_rows` gives four rows $a+jd+is$ in ray coordinates,
$0\le j<4$, $0\le i<k$, with $a,s>0$ and $d>a+ks+N$.
All entries come after $N$. Three cuts place the **entire rows** in
rank order $1,2,4,3$, numbering rows from one.

The first cut completing a distant run of length $3k$ with bounded
stride gives the second row with padding on either side.
If every shift of the next two rows hit this cut, coloring shifts by
an offending row and index would give a monochromatic progression of
shifts and a strictly earlier qualifying run (`first_run_blocks`).
For a fourth-row index $i$ and third-row index $j$, reflect through
the third entry to reach the padded second-row index $k+2j-i$.
The backward extension is early, so avoiding a monotone 4-AP forces
the fourth entry before the third. This covers all $k^2$ comparisons.

This strengthens the earlier three-column and varying-stride results.
The order $1,2,4,3$ itself still avoids monotonicity along each column.

**A finite limit on the four-row argument.**
For any $n\ge0$ and $L>2n$, the four intervals $jL+[0,n]$,
$j=0,1,2,3$, have a finite ordering in which the complete rows
occur in order $1,2,4,3$ and no monotone four-term progression occurs
(`four_band_model`). This covers all overlaps inside their union,
including off-diagonal comparisons. Within each row, order even offsets
before odd ones and recurse after dividing by two. This prevents
increasing three-term progressions within a row. Since $L>2n$, the
row indices of any progression themselves form a progression, and
the row priority prevents monotonicity across four distinct rows.
This model gives no order of the remaining integers. An obstruction
must use more than these finite row comparisons.

**Finite windows and cover time.** Let $T(r)$ be the last zero-based position
of an integer in $[-r,r]$. For a fixed nondecreasing budget $B$, `fits_all_iff`
equates existence of a 4-AP-free listing with $T\le B$ to feasibility on every
finite window $[-R,R]$ under the same individual deadlines $p(x)\le B(|x|)$.
Compactness supplies a single ranking even when the finite witnesses disagree.
Allowing a fresh budget for each window always succeeds by `each_window_fits`.

For arbitrarily large $r$, writing $s=\lfloor r/3\rfloor$, `cover_pair_cost` gives
$T(r)+T(s)\ge 2r+3s-1$. Take a last entry $x$ with $|x|=r$ and choose
same-sign $u$ with $s<|u|<2s$. In $(2u-x,u,x,2x-u)$, either $u$ appears
by $T(s)$ or the exterior endpoint must appear by $T(r)$. Counting distinct
extras excludes every uniform cover bound $T(r)\le Cr+K$ with rational
$C<9/4$. This concerns the
time to cover an interval, a different quantity from the magnitude ratio.

**One deadline versus a shared schedule.** In any finite window we can put
any designated subset first. Use a 3-AP-free order on the window, retaining
its order on the subset and reversing it on the complement. Along a 4-AP
the three comparison signs originally alternate, so even a two-and-two
split cannot be monotone. Consequently for any fixed $k$ every window
of radius $R\ge k$ admits $B(k)=2k$ with the other outer deadlines set to
$2R$. Repeating the construction with a 3-AP-free middle block has a
limitation. On the integer grid, if $[-2,1]$ precedes $[3,6]$ and
$[8,11]$ precedes $[13,17]$, some triple in $[3,11]$ is monotone
(`nine_middle_triple`).

**Combined deadlines.** Every feasible nondecreasing schedule must satisfy
$B(k)+B(3k)\ge8k+3\max(0,k-2-\lfloor3k/5\rfloor)$ at every $k$, regardless
of later growth. For example, the sharp deadlines at 10 and 30 conflict.
Counting entries of magnitude above $5k/3$ already present by $T(k)$
also lets us combine scales without counting the same exterior contribution
twice. Three offsets yield a $12/5$ lower bound on the limsup. Five offsets,
a multiplicity bound of two, and two disjoint bands improve this to
$424/157$. For every rational slope below it and any additive slack,
arbitrarily large $m$ have a violation at one of $75m,90m,108m$
(`three_radius_violation`). This Lean proof is independent of the stronger
computational certificate reported in `lab/flag_sdp/`. Faster schedules
remain possible under these inequalities alone.

**Overlapping grids without a deadline hypothesis.** Write $p(j)$ for
the position of $a+jd$. A descending triple on the ray means
$p(k)<p(j)<p(i)$ with $1\le i<j<k$. The indices need not be equally spaced.

* If the center precedes the first three points on both rays, a descending
  triple occurs on at least one side within nine steps. The proof uses only
  the finite grid. The order
  $0,1,3,-3,4,6,-6,7,8,-1,2,-8,-2,-4,-5,5,-7$ on $[-8,8]$
  avoids both a monotone 4-AP and any such triple (`eight_countermodel`).
* For any bounded set of anchors and every sufficiently large $|d|$, a
  failure at $d$ forces success at **both** $-d$ and $2d$
  (`nine_all_large_steps`). On a single ray eleven points suffice when
  the center precedes the first three. At arbitrarily distant first exits
  $x$ from centered intervals, both rays succeed for every bounded anchor
  $a$ with respective steps $x-a$ and $a-x$ (`bilateral_fans`).
  At each sufficiently distant outward record, a progression of anchors
  shares one of five descending patterns (`synchronized_record_fan`).
* In the earlier nine-point middle interval, only ten oriented arithmetic
  triples need be tested. All nonconsecutive options have signed step
  $-2$ or $-3$ (`nine_oriented`). A separate seven-step obstruction comes
  from the overlapping progressions $(0,1,2,3),(0,2,4,6),(7,4,1,-2)$.
  If each first term precedes its second and each third precedes its fourth,
  avoidance would force $p(2)<p(1)$, $p(4)<p(2)$ and $p(1)<p(4)$.
  The same argument extends to cycles of doubling steps (`doubling_cycle`).

The ray results force rank comparisons but do not place them at the
specific arithmetic indices needed to complete a cycle.

**Synchronization across scales and columns.** Write $D(d)$ for a descending
rank triple within nine steps of a given anchor in direction $d$. On a
center-first grid of radius 36, one of $m=1,2,4$ satisfies both $D(md)$
and $D(-md)$ (`dyadic_bilateral_local`). Indeed, failures on successive
scales must alternate signs. With $p(j)$ the rank at offset $jd$,
failures at $d,-2d,4d$ would imply $p(2)<p(8)<p(-4)<p(2)$.
Two scales alone can fail on a finite grid of radius 18
(`two_scale_countermodel`). Also, failures at $2d,-4d$ force
$p(28)<p(16)<p(14)$ by the progression $(-8,4,16,28)$ and the
order at scale $2d$. This excludes failure at $7d$.

Two related synchronizations are proved separately.

* `scale_rectangle` gives arbitrarily large square arrays of grids after
  any prefix. The anchors form an arithmetic progression and the steps
  form a geometric progression of powers of two. The entire relative
  order of positions $-36$ through $36$ is shared across the array.
* `ordered_grid` works for every listing and every finite row radius.
  Color anchor and step jointly by the order of the row representatives.
  A finite Hales-Jewett argument and integer interpolation make every
  comparison between distinct rows independent of the two chosen columns.
  For an avoider, `bilateral_ordered_grid` applies this at radius 36.
  Among $d,2d,4d$ one spacing gives descending triples of whole rows on
  both sides, with arbitrarily many entries per row.

The descending indices can differ between the two sides and need not
form arithmetic progressions. The signed cycle rules out a pattern of
failures. It does not rule out success at all three scales or force the
six outside comparisons in `seven_cycle`.

**Which triples can be shared?** The 73-row construction now also
forces the order $0,1,3,2$ on rows numbered $0,1,2,3$
(`bilateral_ordered_grid_1243`). A first completed progression supplies
an early row before the Hales-Jewett parameter shifts. Every comparison
between different rows holds independently of the columns.

Finite windows still permit simultaneous success. On $[-R,R]$ a centered
3-AP-free order with zero first has $p(4d)<p(2d)<p(d)$ at every available
nonzero signed step. Putting 0 and 1 first and reversing the remaining
order gives a 4-AP-free ranking with $p(0)<p(1)<p(3)<p(2)$ and
$p(9d)<p(6d)<p(4d)$ for every $9|d|\le R$, $d\ne0$
(`shared_469_model`). These are finite examples.

An infinite listing has an extra constraint. Some fixed anchor
$0\le a<420$ has arbitrarily distant outward records $x=a+420t$.
On the seven grids of steps $d_i=420t/i$ for $1\le i\le7$, index $i$
always represents $x$, which precedes every later index on that grid.
Any descending triple among the first nine indices starts at some
$i\le7$, so it fails on the corresponding grid. In an avoider the grids
for $i=1,3,4,7$ must each have a descending triple nonetheless.
In particular the 4,6,9 choice fails at a successful scale.
The proof allows the successful indices to change with scale and does
not exclude a listing making such changes.

**Changes among successful grids.** A successful grid has some triple
$1\le i<j<k\le9$ with $p(k)<p(j)<p(i)$ in its own coordinates.
The seven original grids alone are compatible. For every $R\ge3780$,
`two_pattern_model` gives a 4-AP-free ranking on $[-R,R]$ with 0 first
and 420 second. At signed steps with $9|d|\le R$ and $d\ne0$ it uses
$(4,6,9)$ except at $d=70,105$, where $(2,3,7)$ works. Thus two
patterns suffice for these seven grids, and the shared record rules out one.

For an infinite avoider, `two_anchor_changes` gives two fixed anchors
$a,b$ with $|a-b|\le15$. For any lower bound on steps we obtain ten
grids as follows.

* At $a$ take steps $mt$ for $m\in\{1680,840,560,420,280,240,210,140\}$
  sharing an outward record $a+1680t$. A failed test forces a success
  at half the step with indices 2, 6 and 8 in increasing rank order.
  Using this implication on the relevant pairs, `four_candidates` leaves
  just $(2,5,7),(2,5,9),(5,6,7),(5,6,9)$ as possibilities for a triple
  common to every successful grid.
* At $b$ take steps $6u$ and $5u$, sharing a point $b+30u$ that occurs
  after all smaller positive integers. These two grids must succeed,
  but the shared point rules out middle index 5 on the first and 6 on
  the second.

Consequently, even after removing all failed grids no single triple works
on every remaining grid. This forces variation in the witnesses.
It does not exclude using different witnesses on different grids.

**Switching across records and shifts.** In a hypothetical avoiding listing,
some residue class modulo 50400 consists entirely of anchors where any choice
of descending triples must change infinitely often between consecutive
successful positive steps. Across grids sharing an outward record, the sets
of starting positions of descending triples take unboundedly many distinct
values as the window size grows. This does not give unbounded diversity at
fixed width nine.

The sparse construction repeats A = (2,3,7) and B = (4,6,9) at infinitely
many scales centered at zero, but omits 3781. On a full grid, AAA, B·B·B
and BA·B force reverse progressions of steps one, two and three (each dot
allows either letter). These exclusions rule out nine consecutive covered
shifts. If an uncovered window has no descending triple, each of nine
reflected windows shares at least five positions with it and therefore has
a descending triple. One of them escapes both A and B. Other triples remain
available, so this excludes only this particular pair as a universal cover.

**General pattern exclusions.** At width thirteen every pair of proposed
triples misses a signed window in every 121 consecutive grid positions.
That window has a descending triple with both gaps at most three. Reflection
reverses an edge of the chosen triple and forces the other choice. Two
rounds would force three consecutive copies of one comparison along an
arithmetic progression.

At width nine, any family sharing two offsets fails. A record also defeats
the 43 triples starting at 1 or starting at 2 and ending before 9. Any
two-pattern cover of all successful signed windows must have a failure
within every 97 consecutive anchors, with nine consecutive successes in
the opposite direction. Every nine consecutive anchors already contain
three consecutive successes in each prescribed direction. These facts do
not yet exclude a general pair at width nine.

For every positive n and every offset b, some anchor among the 50400
points b + r n! (0 ≤ r < 50400) forces different choices at arbitrarily
late successful steps divisible by n!. This excludes selectors depending
eventually on the step modulo a uniformly bounded period, even when
the period depends on the anchor.

**Infinite initial segments and the obstruction to taking limits.**
The answer is four if and only if every avoiding strict total order on
the integers has a point with infinitely many predecessors. Equivalently,
in every two-sided arithmetic progression there must be infinitely many
such points even when only predecessors in that progression count.
Both statements are reformulations. Neither is established unconditionally.

There are avoiding orders whose points with finitely many predecessors
form exactly the set
$S_n=[-n,n]\cup\{(4^j-1)/3:j\ge 0\}$. Compare the integers $1+3x$
by their lowest differing bit, putting $S_n$ first with bit 1 preferred
and its complement second with bit 0 preferred. The sets increase to all
integers. The orders agree on every earlier $S_n$, yet every point in
the limiting order has infinitely many predecessors. New points can
enter before old ones indefinitely. This rules out inferring a listing
from coherent relative order and exhaustion alone.

**A restriction on completing prefixes.** Every listing has arbitrarily
late prefixes for which no order on the two exterior rays together
can both respect the forced comparisons and avoid all monotone triples.
The exterior rays comprise the integers strictly outside the minimum
and maximum values already listed. A forced comparison puts $3b-2a$
before $2b-a$ when $a$ precedes $b$ in the prefix and both later terms
are unplaced. The result allows a different completion at each cut and
uses no interior unplaced points. A completion allowing monotone triples
could still avoid four-term progressions.

For the earlier $11/10$ threshold, the repository also keeps
[rank-distance](Erdos195/TrailingDistance.lean),
[syndetic run](Erdos195/SyndeticRuns.lean), and
[wide-center](Erdos195/WideCenter.lean) theorems.
What remains open: cross-parity separation at or above $\sqrt{2}$,
joint modulo-$4$/modulo-$2m$ separation strictly greater than $2$,
eliminating the exceptional solid symmetric prefix regime without a linear
cover-time hypothesis, and the unrestricted $k=3$ versus $k=4$ question.

**High binary digits.** [`joint_digit_cuts`](Erdos195/JointDigitCuts.lean)
applied with $B=2^s$ for $s\ge1$ covers every word of width $s$ in each
sufficiently high aligned block of bits. Any finite selection of those
positions shares one cut and stride. The factor-four inequalities hold
across all words at each position. Witnesses can differ between positions.

**Remaining gap.** The lowest block may be exceptional. Full factor-four
coverage modulo 2, even for singletons, remains unresolved for hypothetical
4-AP-free listings. [Adenwalla's 5-AP-free listing](Erdos195/DyadicBarrier.lean)
admits full cuts exactly for odd moduli once $N\ge f^{-1}(-1)$, $k>0$
and $K\ge0$. [`parallel_scale_cuts`](Erdos195/ScaleCuts.lean) still
forces factor-four separation in any one prescribed class at every
sufficiently large scale under 4-AP avoidance.

### Earlier unrestricted constraints

* **One cut across all small moduli.** Fix a width $R$ and a prefix length $N$.
  On either ray choose a sufficiently distant record $x$, meaning that it
  precedes all points farther out on that ray. At its rank, beyond $N$,
  every $b$ with $|2b-x|\le R$ is still missing. This includes representatives
  of every residue modulo every $1\le m\le R$. The small anchors $2b-x$
  appear before both $b$ and $x$. Placing $b$ before $x$ would complete
  the forbidden progression ending at $2x-b$.
  See [`simultaneous_record_cut`](Erdos195/RecordWindows.lean).
* **Large inversions in arithmetic progression.** In any fixed residue class,
  after any prefix, for every integer $K$ and length $k\ge1$, there are
  $k$ pairs $(u+j\Delta u,v+j\Delta v)$ with $\Delta u\ne\Delta v$.
  In every pair the second entry appears first and its magnitude exceeds
  four times the first magnitude plus $K$. One coordinate may be constant.
  [The finite record proof](Erdos195/Record65.lean) uses comparisons only in
  $[-390,390]$. Put a positive record at grid coordinate 65 and vary the
  grid step. Each grid must violate a radial comparison. Coloring the steps
  by a violating pair of coordinates lets van der Waerden's theorem select a
  progression of steps with the same witness. [`coset_inversion_runs`](Erdos195/CosetRuns.lean)
  controls translation and the original ranks.
* **One cut between two whole progressions.** Write $p(z)=f^{-1}(qz+r)$
  with $q\ne0$. For each $k\ge2$ a width $W(k)$ works for all listings and
  cosets. At every sufficiently large $t$, one late cut separates two
  $k$-term progressions. Either a run near $2t$ precedes one near $t$, or
  a run near $3t$ precedes one near $2t$, in coset coordinates. The offsets
  have magnitude at most $2W$. The proof chooses the first rank completing
  a run near $2t$, then colors the window near $t$ according to that cut.
  For a point $b$ already seen before the pivot $c$, the anchor $2b-c$
  forces $2c-b$ to precede $c$.
  See [`common_cut_bands`](Erdos195/CommonCut.lean).

### A stronger bounded-ratio obstruction

**Every listing satisfying the bounded-ratio rule for $C<389/97\approx4.01031$
and any real additive slack $K$ contains a monotone 4-AP.** The rule requires
$u$ to precede $v$ whenever $C|u|+K<|v|$. The Lean theorem
[`boundedRatio_lt_389_div_97_with_slack`](Erdos195/Record65.lean)
includes both $C=1+\sqrt2$ and $C=4$.

**Necessary condition for unrestricted avoidance.** By
[`late_coset_inversions`](Erdos195/CosetInversions.lean), in any avoiding
listing, for every $m\ne0$, residue $r$, prefix length $N$, $1\le C<389/97$
and real $K$, there are $u,v\in m\mathbb Z+r$ with
$N<f^{-1}(v)<f^{-1}(u)$ and $|v|>C|u|+K$. This uses the original
magnitudes, even when the residue class is translated.

Suppose an avoiding listing satisfies the rule. Increase $C$ to at least
zero and choose $C<D<389/97$. The [record reduction](Erdos195/RecordReduction.lean)
takes the first entry at or above a sufficiently large positive cutoff, writes it
as $65m+r$ with $0\le r<65$, and restricts the listing to $m\mathbb Z+r$.
In the resulting coordinates 65 precedes every larger integer.
The shift costs at most $(C+1)r$ in the comparison.
For $D|u|<|v|$, the gap $|v|-C|u|$ is at least $\min(1,D-C)$,
so large $m$ absorbs both the shift and $K$.

The [finite certificate](Erdos195/Record65.lean) uses integers from $-390$ to $390$.
It starts with the record comparisons and $u\prec v$ whenever
$389|u|\le97|v|$ and $v\ne0$. It applies transitivity and one AP rule.
If two of the three successive comparisons along a nonconstant 4-AP point
forward, the third must point backward. Each of 82 trials assumes one
comparison, derives a cycle, then retains the opposite comparison.
The final cycle forces both $144\prec134$ and $134\prec144$.
Lean checks the comparisons directly. [A separate Python replay](lab/padic_automata/replay_records.py)
needs only the trial pairs. The shorter [record 150 proof](Erdos195/RecordObstruction.lean)
illustrates the same rules without case splits for $C<17/5$.

### An analytic proof using intervals

The [interval proof](Erdos195/IntervalObstruction.lean) reaches
$C<(3+\sqrt{17})/2$ without a finite search. After eliminating slack
and increasing $C$ slightly if necessary, assume $3<C<(3+\sqrt{17})/2$.
Choose $C/(2C+1)<A<B<2/(C+1)$. Say that $x$ leads if it precedes
every integer in $(Ax,Bx)$. A positive tail record leads by applying the
AP rule to $(2b-x,b,x,2x-b)$ for each $b$ in this interval.

If $x$ leads and $A/(2-B)<y/x<B/(2-A)$, then $y$ leads too.
Indeed, for $Ay<b<By$ we have $y\prec x\prec 2y-b$ and $2b-y\prec b$.
Iterating two nearby scale factors gives leading integers $r,s$ with
$Ar<s<Br$. A sufficiently large initial record makes rounding harmless.
Pick $As<z<Bs$. Then $r\prec s\prec z$, but $z<r/4$ forces $z\prec r$.

The [positive-ray variant](Erdos195/PositiveRay.lean) excludes $C<3$ with
arbitrary slack using only comparisons of positive integers. It even allows
an arbitrary injective ranking on those inputs and needs avoidance only
of increasing 4-APs there.

### The elementary argument

[`boundedRatio_lt_silverRatio_with_slack`](Erdos195/TailRecord.lean) improves the
[earlier finite witness](kg/nodes/lean/lean-195-joint23-sharp-ratio.md) from $15/7$
to $1+\sqrt{2}$. If a listing avoids monotone 4-APs, then for every real
$C<1+\sqrt{2}$ and every real $K$ there are integers $u,v$ with
$|v|>C|u|+K$ for which $v$ appears before $u$ (take nonnegative $C,K$ by increasing them if needed).

Let $x$ be the first listed integer in $[N,\infty)$, set $r=\sqrt{2}-1$,
and take $b=\lfloor rx\rfloor$. Since $2x-b>x$, it appears later than $x$.
Thus $2b-x,b,x$ cannot appear in that order. But as $N$ grows, the two
successive magnitude ratios $b/(x-2b)$ and $x/b$ both tend to $1/r$,
since $1-2r=r^2$. Both denominators grow without bound, so a bounded-ratio
rule with any smaller constant eventually forces both comparisons despite $K$.

The record certificates above leave $C=389/97$ and larger constants unresolved in Lean. The finite
SAT experiments in Corridor II concern specific constants and windows.
This argument does not settle whether an unrestricted avoiding listing exists.

### Building & Verifying Locally

```powershell
cd 195
lake build
python3 lab/padic_automata/replay_records.py
```
