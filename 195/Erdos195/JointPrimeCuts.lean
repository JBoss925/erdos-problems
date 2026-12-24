module

public import Erdos195.PrimeCuts
import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace Erdos195

open Filter

/-- A common cut for a finite collection of moduli. The starting points
may depend on the modulus and residue, but the cut and stride cannot. -/
def JointCuts (f : ℕ ≃ ℤ) (P : Set Nat.Primes) : Prop :=
  ∀ S : Finset Nat.Primes, (↑S : Set Nat.Primes) ⊆ P →
    ∀ k : ℕ, 0 < k → ∀ (N : ℕ) (K : ℤ), ∃ n : ℕ, ∃ d : ℤ,
      ∀ p ∈ S, CutAt f k p N K n d

private theorem weaken_cut {f : ℕ ≃ ℤ} {k p N n l : ℕ} {K d : ℤ}
    (h : CutAt f (l+1) p l l n d) (hk : k ≤ l) (hN : N ≤ l) (hK : K ≤ l) :
    CutAt f k p N K n d := by
  obtain ⟨hd,div,u,v,res,sep⟩ := h
  refine ⟨hd,div,u,v,res,?_⟩
  intro a b i j hi hj
  obtain ⟨late,before,after,gap⟩ := sep a b i j (by omega) (by omega)
  exact ⟨hN.trans_lt late,before,after,by omega⟩

/-- Compactness upgrades the finite projection bound to one fixed family
of primes. Every finite subfamily works simultaneously for arbitrary
demands, and the excluded primes have finite reciprocal sum. -/
theorem joint_prime_cuts {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ P : Set Nat.Primes, JointCuts f P ∧
      Summable (fun p : ↥(Pᶜ) => 1/(p.val : ℝ)) ∧
      ¬ Summable (fun p : ↥P => 1/(p.val : ℝ)) := by
  classical
  obtain ⟨H,pool⟩ := prime_cut_budget
  let I := Finset Nat.Primes × ℕ
  choose n d loss nn bound good using fun i : I =>
    pool (i.2+1) (by omega) hno i.2 i.2 i.1
  let U := Ultrafilter.of (atTop : Filter I)
  let ok (p : Nat.Primes) (i : I) := CutAt f (i.2+1) p i.2 i.2 (n i) (d i)
  let P := {p : Nat.Primes | ∀ᶠ i in (U : Filter I), ok p i}
  have above (j : I) : ∀ᶠ i in (U : Filter I), j ≤ i :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have sync : JointCuts f P := by
    intro S hS k _ N K
    have all : ∀ᶠ i in (U : Filter I), ∀ p ∈ S, ok p i :=
      (eventually_all_finset S).mpr (fun p hp => hS hp)
    obtain ⟨i,hi,hbig⟩ := (all.and (above (S,k+N+K.toNat))).exists
    have hb : k+N+K.toNat ≤ i.2 := hbig.2
    exact ⟨n i,d i,fun p hp => weaken_cut (hi p hp) (by omega) (by omega) (by omega)⟩
  have small : Summable (fun p : ↥(Pᶜ) => 1/(p.val : ℝ)) := by
    apply summable_of_sum_le (c := H) (fun _ => by dsimp; positivity)
    intro S
    let emb : ↥(Pᶜ) ↪ Nat.Primes := ⟨Subtype.val,Subtype.val_injective⟩
    have miss : ∀ᶠ i in (U : Filter I), ∀ p ∈ S, ¬ ok p.val i := by
      apply (eventually_all_finset S).mpr
      intro p _
      have dich : ∀ᶠ i in (U : Filter I), ok p.val i ∨ ¬ ok p.val i :=
        Eventually.of_forall (fun i => Classical.em _)
      exact (Ultrafilter.eventually_or.mp dich).resolve_left p.property
    obtain ⟨i,hi,hbig⟩ := (miss.and (above (S.map emb,0))).exists
    have sub : S.map emb ⊆ i.1 := hbig.1
    let e : ↥S → ↥i.1 := fun p => ⟨p.val.val,sub (Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩)⟩
    have inj : Function.Injective e :=
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥i.1 => z.val) h))
    rw [← Finset.sum_attach]
    calc
      _ ≤ ∑ p : ↥S, loss i (e p) := Finset.sum_le_sum fun p _ =>
        le_of_not_gt (fun h => hi p.val p.property (good i (e p) h))
      _ = ∑ p ∈ Finset.univ.image e, loss i p := (Finset.sum_image inj.injOn).symm
      _ ≤ ∑ p, loss i p := Finset.sum_le_univ_sum_of_nonneg (nn i)
      _ ≤ H := bound i
  refine ⟨P,sync,small,?_⟩
  intro big
  exact Nat.Primes.not_summable_one_div ((summable_subtype_and_compl (s := P)).mp ⟨big,small⟩)

end Erdos195
