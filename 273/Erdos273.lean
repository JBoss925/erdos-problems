module

public import Erdos273.Statement
public import Erdos273.Basic
public import Erdos273.SystemO
public import Erdos273.SystemOCompact
public import Erdos273.Obstructions
public import Erdos273.BBMSTData
public import Erdos273.BBMST

/-!
# Erdős Problem #273

Root library module for the Lean 4 formalization of Erdős Problem #273 (covering systems of `ℤ`
with distinct moduli of the form `p - 1`, `p ≥ 5` prime):
- `Erdos273.Statement`: Verbatim DeepMind `FormalConjectures/ErdosProblems/273.lean` predicate.
- `Erdos273.Basic`: Even/Odd Split Theorem, `CongMap`, `CoverTree`, `powMod`, `PrattCert`, `PrimeBST`.
- `Erdos273.SystemO`: 432-congruence System O and 433-congruence no-`p = 5` covering theorems.
- `Erdos273.SystemOCompact`: Compact 252-congruence System O (`max p = 604,801`) and 253-congruence
  no-`p = 5` world-record covering theorems.
- `Erdos273.Obstructions`: All 8 Tier-1 structural & obstruction theorems (Profinite Affine Rigidity,
  Exact Parity Conservation, `p_max ≥ 71`, `|S| ≥ 18`, 5-smooth impossibility, `ω(lcm) ≥ 4`,
  Dirichlet `χ₃` 3-free `ω(lcm) ≥ 11`, Generalized Composite Leaf-Killing).
- `Erdos273.BBMSTData` & `Erdos273.BBMST`: Exact finite-rational BBMST (2022) Distortion Method +
  Infinite-Tail Union Bound, proving `p_max > 947` (`p_max ≥ 953`), infinite 7-smooth impossibility,
  and `ω(lcm_i (p_i - 1)) ≥ 5`.
-/
