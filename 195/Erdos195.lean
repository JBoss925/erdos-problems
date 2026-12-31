module

public import Erdos195.Statement
public import Erdos195.Basic
public import Erdos195.UpperBound
public import Erdos195.TwoRay
public import Erdos195.ForcedDigraph
public import Erdos195.LanglandsBridges
public import Erdos195.Obstructions
public import Erdos195.Phase2Discoveries
public import Erdos195.BoundedRatioAndBase3
public import Erdos195.Joint23AndSharpRatio
public import Erdos195.TailRecord
public import Erdos195.RecordReduction
public import Erdos195.RecordObstruction
public import Erdos195.Record380
public import Erdos195.Record60
public import Erdos195.Record65
public import Erdos195.RecordWindows
public import Erdos195.RecordGrids
public import Erdos195.CosetRuns
public import Erdos195.CommonCut
public import Erdos195.FactorFourCut
public import Erdos195.ParityCut
public import Erdos195.ParallelAnchors
public import Erdos195.ParallelPairs
public import Erdos195.ParityChildren
public import Erdos195.BinaryChildren
public import Erdos195.ParitySeparation
public import Erdos195.RootCrossGap
public import Erdos195.NestedSeparation
public import Erdos195.NearDouble
public import Erdos195.ExactDouble
public import Erdos195.SolidPrefix
public import Erdos195.StrongSolidDouble
public import Erdos195.CommonScale
public import Erdos195.ExactSpacing
public import Erdos195.RecordOverlap
public import Erdos195.Thirteen
public import Erdos195.ColumnTriples
public import Erdos195.ManyInversions
public import Erdos195.TripleSets
public import Erdos195.TripleRuns
public import Erdos195.DenseStride
public import Erdos195.MedianTriples
public import Erdos195.FanningRuns
public import Erdos195.FirstAligned
public import Erdos195.ParallelFour
public import Erdos195.FourBands
public import Erdos195.Windows
public import Erdos195.CoverCost
public import Erdos195.BlockWindows
public import Erdos195.NineTurns
public import Erdos195.PairFamily
public import Erdos195.TripleScale
public import Erdos195.PairFive
public import Erdos195.FiveCost
public import Erdos195.TwoBandsCost
public import Erdos195.DeadlineCost
public import Erdos195.RecordFan
public import Erdos195.Bilateral
public import Erdos195.NineRays
public import Erdos195.NineSharp
public import Erdos195.MiddleCycle
public import Erdos195.NineRefined
public import Erdos195.ScaleCycle
public import Erdos195.DyadicSharp
public import Erdos195.ScaleRectangle
public import Erdos195.GridOffsets
public import Erdos195.OrderedGrid
public import Erdos195.AllDrops
public import Erdos195.SharedTriples
public import Erdos195.RecordScales
public import Erdos195.TwoPattern
public import Erdos195.SuccessChanges
public import Erdos195.TwoAnchors
public import Erdos195.SwitchAnchors
public import Erdos195.SparseSwitch
public import Erdos195.RecordProfiles
public import Erdos195.SwitchWord
public import Erdos195.CosetSwitch
public import Erdos195.PairReflection
public import Erdos195.ShortThirteen
public import Erdos195.EdgeEscape
public import Erdos195.InfinitePred
public import Erdos195.BitOrder
public import Erdos195.InfiniteCut
public import Erdos195.AdaptiveCut
public import Erdos195.ThinRay
public import Erdos195.Remainder
public import Erdos195.NestedCuts
public import Erdos195.MassProfile
public import Erdos195.VectorRoute
public import Erdos195.BlockFlux
public import Erdos195.OddInsertion
public import Erdos195.Feedback
public import Erdos195.ExtraPair
public import Erdos195.DyadicShell
public import Erdos195.ShellOrder
public import Erdos195.StepSpectrum
public import Erdos195.ShellAnnulus
public import Erdos195.ReflectionCost
public import Erdos195.RouteComparison
public import Erdos195.DisjointSteps
public import Erdos195.Fusion
public import Erdos195.ShellFusion
public import Erdos195.Consensus
public import Erdos195.ShellVote
public import Erdos195.ChildReflection
public import Erdos195.TripleBudget
public import Erdos195.ReflectionVote
public import Erdos195.ExactVote
public import Erdos195.ReverseChild
public import Erdos195.BeyondShell
public import Erdos195.BlockCross
public import Erdos195.RadialPair
public import Erdos195.BlockOverlap
public import Erdos195.BandForce
public import Erdos195.BandTriple
public import Erdos195.BandInteraction
public import Erdos195.NoRadialMerge
public import Erdos195.BandExtend
public import Erdos195.BandJoint
public import Erdos195.ThreeBandGrid
public import Erdos195.RadialObstruction
public import Erdos195.TwoBandGrid
public import Erdos195.TwoCutObstruction
public import Erdos195.RecordEscape
public import Erdos195.RecordStretch
public import Erdos195.OverlapCount
public import Erdos195.Eight
public import Erdos195.LinearCoverCross
public import Erdos195.RootTrailingDistance
public import Erdos195.EverywhereSuperlinear
public import Erdos195.ReflectedCover
public import Erdos195.ResidueConflict
public import Erdos195.OddRefinement
public import Erdos195.TailParityRigidity
public import Erdos195.FullReflection
public import Erdos195.TrailingDistance
public import Erdos195.LeadingBlocks
public import Erdos195.SyndeticRuns
public import Erdos195.RankVariation
public import Erdos195.RootChildren
public import Erdos195.Annulus
public import Erdos195.ScaleCuts
public import Erdos195.PrimeCuts
public import Erdos195.JointPrimeCuts
public import Erdos195.ProductChain
public import Erdos195.ProductCuts
public import Erdos195.JointDigitCuts
public import Erdos195.DyadicBarrier
public import Erdos195.CosetInversions
public import Erdos195.IntervalObstruction
public import Erdos195.PositiveRay
public import Erdos195.FlagBarriersAndTwinNoGo
public import Erdos195.Continuous
public import Erdos195.MixedRadix
public import Erdos195.WaveTheorems

/-!
# Erdős Problem #195

Root library module for the Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of
Erdős Problem #195 (longest guaranteed monotone arithmetic progression in permutations
`f : ℕ ≃ ℤ`):

- `Erdos195.Statement`: Verbatim DeepMind `FormalConjectures/ErdosProblems/195.lean` and
  `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean` definitions (`List.IsAPOfLengthWith`,
  `List.IsAPOfLength`, `HasMonotoneAP`, `Erdos195Set`, `Erdos195Answer`).
- `Erdos195.Basic`: Index/difference/rank equivalences, monotonicity in `k`, affine & scaling
  symmetries, `Nat.nth` injective ranking compression, coset-restriction invariance, elementary
  lower bound `k ≥ 3` (`unavoidable_three`), Márquez two-ray `Clean`/`Ahead`/`NoCross`
  definitions and necessity theorem, and Martini's rank-growth function `rankGrowth`.
- `Erdos195.UpperBound`: Full formalization of Adenwalla's (2022) Theorem 1 (`k ≤ 4`), matching
  DeepMind's `erdos_195.variants.leq_4_bound` and `leq_5_bound`, bracketing Erdős Problem #195
  to `Erdos195Answer 3 ∨ Erdos195Answer 4` with exact equivalences `erdos195Answer_three_iff`
  and `erdos195Answer_four_iff`.
- `Erdos195.TwoRay`: Sufficiency & full equivalence of Márquez's `three_iff_no_cross`
  (`erdos195Answer_three_iff_noCross`), Twin-Ray sufficiency (`twinRay_sufficiency`), and
  Inverse-Coordinate Gap-Collapse (`gap_collapse_rankGrowth`, `rankGrowth_le_iff_exists_injective_rank`).
- `Erdos195.ForcedDigraph`: Closed-3-AP Prefix Law, Forced-Precedence Digraph `D(P_n)`, strict
  acyclicity (`forced_digraph_acyclic`), 6-term Pincer 2-Cycle obstruction
  (`pincer_two_cycle_obstruction`), Source-Peeling Law, and Ancestor-Cone rank bound
  (`ancestor_cone_rank_bound`).
- `Erdos195.LanglandsBridges`: Coset-Bias Contraction Lemma & Linear-Rank Equidistribution vs.
  Superlinear Blow-Up Dichotomy, Mirsky-Layer 4-AP-Freeness & 2D poset embedding injectivity,
  2-adic Valuation Zig-Zag Dichotomy & 3-adic Ball-Convexity Selective Kill, and Scale-Invariant
  `3x ≺ 2x` Rigidity Theorem.
- `Erdos195.Obstructions`: Sikora Stone-space translation-invariant probability measure no-go,
  Rosales Theorems 1 & 3 (Extremum Trap & Parity-Block Reflection), global/ray 3-AP-free parity
  separation, self-contained Van der Waerden's theorem + finite monotone-cover obstruction, and
  Automatic Pumping Bound (`SyncDFA2`).
- `Erdos195.Phase2Discoveries`: Edge-witness bijection, Convex-Hull Cycle Localization & filled-
  interval acyclicity, Level-2/3 inductive closure `ForcedClosure` (`D^(∞)`), global non-`ω`
  2-adic Twin-Ray witnesses (`lt2Dual`/`lt2Colex`), 6-element Ho 4-stream deadlock, 4-line
  purely balanced `(2+2)` twin Ho deadlock, sign-parity odd-`d` elimination, zero-overhang
  coset-averaged `limsup` reduction, and zero-`q`-loss Fourier–Coset Contraction.
- `Erdos195.BoundedRatioAndBase3`: Rational `K`-elimination, 6-element zero-SAT refutations for
  `C < 5/3` and `C < 2`, non-automaticity of 2-scale-invariant 4-AP-free `ω`-orders, Base-3
  Safe-Completion Cantor Trap (`lt3Perm`), and Universal Base-3 Coset-Barrier No-Go Theorem.
- `Erdos195.Joint23AndSharpRatio`: Zero-branching 7-line refutation of `BoundedRatio f C K` for
  ALL `C < 15/7` and arbitrary `K : ℝ` on `ℤ`, Joint `(2,3)`-scale rigidity (`x ≺ -4x`),
  `2/3`-contraction & universal power-of-2 dominance, and 2-scale polynomial halo-reach bound.
- `Erdos195.TailRecord`: Tail inversions exclude all bounded ratios below 1 + √2.
- `Erdos195.RecordReduction`: Normalize a positive tail record on an affine coset.
- `Erdos195.RecordObstruction`: The 215-comparison certificate at 150 excludes C < 17/5.
- `Erdos195.Record380`: The 1,727-comparison certificate excludes C < 71/20 with slack.
- `Erdos195.ScaleOverlap` and `ScaleTransfer`: Power ratios and integer rounding at large scales.
- `Erdos195.IntervalPropagation` and `IntervalObstruction`: Analytic bound (3 + √17)/2.
- `Erdos195.PositiveRay`: Positive inputs alone suffice below C = 3.
- `Erdos195.Record60` and `Record65`: Finite case splits exclude C < 4 and C < 389/97.
- `Erdos195.RecordWindows`: Simultaneous missing residue representatives at record cuts.
- `Erdos195.RecordGrids` and `CosetRuns`: Progressions of late inversion pairs in every coset.
- `Erdos195.CommonCut`: A single late cut separates two progressions at each large scale.
- `Erdos195.FactorFourCut`: One cut separates whole progressions in a coset.
- `Erdos195.ParityChildren`: Both children of any coset have simultaneous additive inversions.
- `Erdos195.ScaleCuts`: Equal-stride progressions occur at every sufficiently large scale.
- `Erdos195.JointPrimeCuts`: One cut and stride serve arbitrary finite subfamilies of primes.
- `Erdos195.CosetInversions`: Every affine copy contains arbitrarily late large inversions.
- `Erdos195.AnchorEscape`, `AnnularColors`, `PathGain`, `ReflectionPath`: Reflection transfer heights and colored crossing-gain paths on annular progressions.
- `Erdos195.ExactDouble`: Exact factor-two sibling separation (`exact_double`, `parity_or_exact_double`) whenever joint cross-parity separation fails.
- `Erdos195.SolidPrefix`: Arbitrarily wide solid symmetric leading intervals (`solidBall_expand`, `solid_prefix`) preceding symmetric trailing centers.
- `Erdos195.RootCrossGap`: Cross-parity separation, permanent lead, midpoint rigidity, and full reflection pushed to every rational factor `P/Q < √2`.
- `Erdos195.StrongSolidDouble`: Exact factor-two separation across all even moduli `2m` (`strong_exact_double_mod`, `strong_parity_or_exact_double_mod`) and solid symmetric prefixes (`strong_solid_prefix`) below `√2`.
- `Erdos195.LinearCoverCross`: Superlinear cover time in the solid symmetric prefix regime (`superlinear_cover_of_no_crossGap`) and hereditary cross-child separation below `√2` in every affine coset under linear cover (`linear_cover_forces_coset_crossGap`).
- `Erdos195.RootTrailingDistance`: Lipschitz trailing rank-distance (`root_trailing_distance`, constant `16`) and syndetic leading blocks (`root_syndetic_leading_blocks`) below every rational `P/Q < √2`.
- `Erdos195.EverywhereSuperlinear`: Uniform interval rank variation (`rank_variation_uniform`), everywhere superlinear cover divergence (`everywhere_superlinear_cover_of_no_crossGap`), hereditary `FrequentlyLinearRank` coset cross-separation below `√2`, `boundedRatio_linear_cover` / `boundedRatio_forces_coset_crossGap`, and `master_linear_rank_trichotomy`.
- `Erdos195.TailParityRigidity`: Two-ray tail parity lock (`threeAPFree_two_ray_parity_lock`), factor-2 parity-dominance obstruction (`threeAPFree_tail_forced_parity_dominance`), and impossibility of compatible 3-AP-free tail completions at balanced covers and wide symmetric trailing centers.
- `Erdos195.FlagBarriersAndTwinNoGo`: Single-Cut 2-Adic Escape Barrier (`precEscape R` on all of
  `ℤ`, 0 monotone 4-APs), Outward Sign-Pincer 6-AP & exact `3/2` density inequality, Finitary
  Szemerédi Atom-Annihilation Lemma (`±m * t`), and zero-SAT 5-line 3-Band Twin-Ray Obstruction.
- `Erdos195.Continuous`: Continuous Erdős #195 — alternating-bit-flip involution `h(x) = x ⊕ 1/3`
  (functional equations, involution, Lebesgue measure preservation, ZERO monotone 5-APs), Sharp
  Half-Length Wall, symmetric `R = 4` polarity shells (`k_cont^{a.e.} ≤ 5`) and staggered
  `(R, s) = (4, 2)` polarity shells (`k_cont^{a.e.} ≤ 4`, exact continuous Adenwalla counterpart).
- `Erdos195.MixedRadix`: Universal Mixed-Radix Digit-Permutation 4-AP Theorem — every mixed-radix
  digit map on `[0, 1)` has a positive-measure family of monotone 4-APs, so
  `k_cont^{mixed-radix}([0, 1)) = 4` exactly.
- `Erdos195.WaveTheorems`: Gabor Sideband-to-Local-Coset Lifting, Domain-Wall Collision Dichotomy,
  2-Adic Reverse-Monotonicity, unified Horn closure `ForcedInf`, Sharp Aspect-Ratio `ρ* = 2`
  Continuous 3-AP Theorem, negative-base scale-invariant rigidity, piecewise-continuous permuton
  bound, and Connected-Torus 2-Slice Crossover Obstruction.
-/
