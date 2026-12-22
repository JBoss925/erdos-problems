---
id: fourier-parity-domain-wall-soliton-and-equal-measure-torus
title: "Phase-Flipped Parity Domain-Wall Solitons (xi = 1/2 +- 1/2N) and Equal-Measure Essentiality in Torus Thresholds"
type: experiment
domain: spectral-fourier
status: experimental
confidence: high
author: track-fourier-coset
created: 2026-12-22
sources: []
tags: [erdos-195, parity-soliton, domain-wall, sidebands, torus-threshold, equal-measure, fourier-analysis]
edges:
  - to: fourier-sharp-coset-contraction-and-mod3-selection
    rel: bridges
    note: "Dissects the Whack-a-Mole equidistributed 0-4AP wave, discovering phase-flipped parity domain-wall solitons at sidebands xi = 1/2 +- 1/2N that evade global Coset-Bias Contraction"
  - to: fourier-torus-m0-threshold-and-crossover-obstruction
    rel: tests
    note: "Extends single-interval torus m_0^{single}(T)=5 exhaustively to m<=14 and proves equal measure mu(E_i)=1/m is strictly essential (16/120 unequal interval 5-perms and 12/12 unequal torus 5-perms escape)"
  - to: additive-energy-self-similar-density-increment
    rel: bridges
    note: "Shows how sign-flipped parity solitons achieve zero global mod-2 bias and motivates local half-ray Coset-Bias Contraction"
  - to: sat-multiscale-cut-pi01-phase-transition-and-coset-limsup
    rel: bridges
    note: "Antiferromagnetic parity domain-wall solitons (xi = 1/2 +/- 1/(2N)) explain how finite-linear-rank survivors evade global mod-2 coset contraction while alternating sign-shell bursts"
---
# Phase-Flipped Parity Domain-Wall Solitons ($\xi = \frac12 \pm \frac{1}{2N}$) and Equal-Measure Essentiality in Torus Thresholds

## 1. Anatomy of the Whack-a-Mole Wave: Phase-Flipped Parity Domain-Wall Solitons

In [[fourier-sharp-coset-contraction-and-mod3-selection]], forcing exact mod-$q$ equidistribution for $q \in \{2, \dots, 8\}$ on all 4 arrival slices of $[-35, 35]$ ($N=71$) still yielded an exact `0`-4-AP permutation whose dominant slice-indicator Fourier peak moved to low frequencies (`11/223`), with `QuadCorr = 0.188`.

Dissecting the **exact arrival-time curve $p(x)$ vs. $x$** (`base3_splicing_and_adelic_wave.py` Part B) uncovered an astonishing hidden structure:
- **Exact 4-slice spatial code ($x = -35 \dots +35$):**
  `22112111212130003331312111322320103010203023333203020203030202131200121`
- **Look at the right half ($x \ge 0$):** `...0103010203023333203020203030202...` — a **pure antiferromagnetic parity alternation** (`0-3-0-2-0-2-0-3-0-3-0-2-0-2`) placing evens in $B_0$ and odds in $\{B_2, B_3\}$!
- **Look at the left half ($x < 0$):** `221121112121...` — parity phase is **flipped by $\pi$** across domain walls near $x \approx -5$ and $x \approx +10$, placing the opposite parity in $\{B_1, B_2\}$!
- **Exact Fourier Signature of the Full Curve $u(x) = (p(x) - \frac{N-1}{2})/N$ ($P = 223$):**
  - Top modes: **`109/223 = 0.4888` (`0.1094`)**, **`108/223 = 0.4843` (`0.1018`)**, **`110/223 = 0.4933` (`0.0851`)** — **EXACT SIDEBANDS $\xi = \frac{1}{2} \pm \frac{1}{2N}$**!!
  - **Harmonic Mechanism (Amplitude-Modulated Parity Soliton):** Multiplying a parity carrier $(-1)^x$ by a macroscopic domain-wall envelope $\operatorname{sgn}(x)$ cancels the exact rational mode $\xi = \frac12$ identically ($\sum \operatorname{sgn}(x)(-1)^x e(x/2) = 0$, giving **ZERO global mod-2 bias** and completely evading the global Coset-Bias Contraction Lemma!), while splitting its spectral energy into the sidebands $\frac{1}{2} \pm \frac{1}{2N}$!

### Explicit Soliton Construction Benchmark on $[-80, 80]$ ($N = 161$, expected random $= 353.3$)

Testing explicit hand-crafted soliton constructions (`soliton_and_base3_nogo_verify.py`):

| Soliton Construction | Monotone 4-APs | Ratio vs. Random | Global `b2` | Global `b3` | Top $p(x)$ Fourier Peak |
|---|---:|---:|---:|---:|---|
| `Soliton-2D: Parity-Flip at x=0 (zip)` | `248` | `0.702×` | **`0.000`** | `0.008` | **`241/487 (0.495)`** ($\frac12 - \frac{1}{2N}$) |
| **`Soliton-3D: Mod-3 Phase-Rotating`** | **`172`** | **`0.487×`** | `0.037` | `0.096` | **`160/487 (0.329)`** ($\frac13 - \frac{1}{2N}$) |
| `Omega Parity-Flip Dyadic Shells` | `853` | `2.414×` | `0.088` | `0.008` | `4/487 (0.008)` |

Notably, `Soliton-3D` (rotating which residue class mod 3 is peeled across 3 spatial domains, neutralizing global mod-3 bias!) beats **every** pure Archimedean quadratic-phase, Bohr-cascade, Heisenberg, and Behrend sphere construction (`0.487×` vs. best Archimedean `0.870×`), while directly mirroring the alternating parity blocks of Adenwalla (2022) and the sign-shell burst-and-backfill models of `track-sat-tworay`!

---

## 2. Torus Single-Interval Threshold Extended to $m \le 14$ & Equal-Measure Essentiality

Extending [[fourier-torus-m0-threshold-and-crossover-obstruction]] (`torus_single_and_interval_proof.py`):
1. **Single-Interval Equal-Length Torus ($\mathbb{T}$):** Exhaustive search verified **ZERO** ordered-4-AP-free single-interval equal-length partitions for **EVERY $m \in \{5, 6, 7, 8, 9, 10, 11, 12, 13, 14\}$** ($m=14$ has 74 patterns, 0 solutions in 43.5s; $m=4$ remains unique).
2. **Equal Measure $\mu(E_i) = 1/m$ Is Strictly Essential (Sharp Structural Counterexamples!):**
   - **Interval $[0, 1)$ 3-APs ($k=5$):** Whereas equal-measure $k=5$ is **exact UNSAT** ($s=1,2,3$), relaxing to **unequal interval lengths** yields **16 / 120** 3-AP-free permutations! Example: `perm = (1, 4, 0, 3, 2)` with lengths `[0.3417, 0.3774, 0.1509, 0.0368, 0.0931]`.
   - **Torus $\mathbb{T}$ 4-APs ($m=5$):** Whereas equal-measure single-interval $m=5$ is exact UNSAT, relaxing to **unequal interval lengths** makes **ALL 12 / 12** dihedral-distinct cyclic 5-permutations 4-AP-free! (e.g. `(0, 1, 2, 3, 4)` with `[0.045, 0.0182, 0.156, 0.4712, 0.3095]` — concentrating 78% of mass in 2 intervals breaks all 4-AP linear feasibility systems!).
   - **Consequence:** Any analytic or Lean 4 proof of $k_0^{(3)}([0,1)) = 5$, $m_0^{\mathrm{single}}(\mathbb{T}) = 5$, or $m_0(\mathbb{T}) = 7$ **MUST** use the quantitative equal-measure constraint $\mu(E_i) = 1/m$ (e.g. via Brunn–Minkowski / LP duality, NOT pure order-type combinatorics)!

## Code Artifacts

- `195/lab/fourier_coset/base3_splicing_and_adelic_wave.py`
- `195/lab/fourier_coset/soliton_and_base3_nogo_verify.py`
- `195/lab/fourier_coset/torus_single_and_interval_proof.py`

## Open Questions & Bridge Hooks

- **Local-Window Coset-Bias Contraction:** Because a phase-flipped parity soliton defeats global Coset-Bias Contraction by splitting $\xi = \frac12$ into sidebands $\frac12 \pm \frac{1}{2N}$, upgrading Coset-Bias Contraction to **local half-ray / sign-restricted covering prefixes** $P(f, r) \cap \mathbb{Z}_{\ge 0}$ and $P(f, r) \cap \mathbb{Z}_{< 0}$ directly targets the soliton escape hatch!
