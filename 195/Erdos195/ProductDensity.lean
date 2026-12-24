module

public import Erdos195.ProductWindows
public import Erdos195.DenseFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

open Finset

variable {S : Finset Nat.Primes} {M : ℕ} {C : ℝ}

def richSide (E : Finset (PrimeBox S)) (v : PrimeBox S → ℤ) (M : ℕ) (C : ℝ) :=
  ∀ a : Fin M, (Fintype.card (PrimeBox S) : ℝ) ≤
    C * (E.filter fun x => (M : ℤ) ∣ v x - a.val).card

private theorem combine_mod {p : ℕ} (hc : M.Coprime p) {z : ℤ} {a : ℕ}
    (h : (M : ℤ) ∣ z - ↑(a % M)) (g : (p : ℤ) ∣ z - ↑(a % p)) :
    (↑(M*p) : ℤ) ∣ z - a := by
  have lift (n : ℕ) (t : (n : ℤ) ∣ z - ↑(a % n)) : (n : ℤ) ∣ z - a := by
    have e : a ≡ a % n [MOD n] := by simp [Nat.ModEq]
    simpa using dvd_add t (Nat.modEq_iff_dvd.mp e)
  rw [Nat.cast_mul]
  exact hc.isCoprime.mul_dvd (lift M h) (lift p g)

private theorem side_budget (hM : 0 < M) (hC : 0 < C)
    (E : Finset (PrimeBox S)) (v : PrimeBox S → ℤ)
    (hv : ∀ x (p : S), (p.val.val : ℤ) ∣ v x - (x p).val)
    (h : richSide E v M C) :
    ∃ loss : S → ℝ, (∀ p, 0 ≤ loss p) ∧ (∑ p, loss p) ≤ M*(4*C) ∧
      ∀ p : S, M.Coprime p.val.val → loss p < 1/(p.val.val : ℝ) →
        richSide E v (M*p.val.val) (C*(2*p.val.val)) := by
  classical
  let A (a : Fin M) := E.filter fun x => (M : ℤ) ∣ v x - a.val
  choose L nn bd hit using fun a : Fin M =>
    dense_fibers (fun p : S => p.val.val) (fun p => p.val.property.pos) (A a) C hC (h a)
  refine ⟨fun p => ∑ a, L a p, fun p => sum_nonneg fun a _ => nn a p, ?_, ?_⟩
  · rw [sum_comm]
    exact (sum_le_sum (fun a _ => bd a)).trans (by simp)
  intro p hc hp r
  let a : Fin M := ⟨r.val % M, Nat.mod_lt _ hM⟩
  let b : Fin p.val.val := ⟨r.val % p.val.val, Nat.mod_lt _ p.val.property.pos⟩
  have ha := hit a p (lt_of_le_of_lt (single_le_sum (f := fun i => L i p)
    (fun i _ => nn i p) (mem_univ a)) hp) b
  have sub : ((A a).filter fun x => x p = b) ⊆
      E.filter fun x => (↑(M*p.val.val) : ℤ) ∣ v x - r.val := by
    intro x hx
    obtain ⟨hx,eq⟩ := mem_filter.mp hx
    obtain ⟨he,hm⟩ := mem_filter.mp hx
    have hv' := hv x p
    rw [eq] at hv'
    exact mem_filter.mpr ⟨he, combine_mod hc hm hv'⟩
  apply (h a).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card sub)) (by positivity))) hC.le

variable {f : ℕ ≃ ℤ} {l : ℕ}

def CutWindow.Rich (w : CutWindow f S l) (M : ℕ) (C : ℝ) :=
  (M : ℤ) ∣ w.d ∧ richSide w.E w.v M C ∧ richSide w.F w.u M C

theorem CutWindow.extend_budget (w : CutWindow f S l) (hM : 0 < M) (hC : 0 < C)
    (h : w.Rich M C) :
    ∃ loss : S → ℝ, (∀ p, 0 ≤ loss p) ∧ (∑ p, loss p) ≤ M*(8*C) ∧
      ∀ p : S, M < p.val.val → loss p < 1/(p.val.val : ℝ) →
        w.Rich (M*p.val.val) (C*(2*p.val.val)) := by
  obtain ⟨L,nL,bL,gL⟩ := side_budget hM hC w.E w.v (fun x p => (w.terms x p).2) h.2.1
  obtain ⟨R,nR,bR,gR⟩ := side_budget hM hC w.F w.u (fun x p => (w.terms x p).1) h.2.2
  refine ⟨fun p => L p + R p, fun p => add_nonneg (nL p) (nR p), ?_, ?_⟩
  · rw [sum_add_distrib]; linarith
  intro p hp hl
  have hc := (p.val.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM hp)).symm
  exact ⟨by rw [Nat.cast_mul]; exact hc.isCoprime.mul_dvd h.1 (w.div p),
    gL p hc ((le_add_of_nonneg_right (nR p)).trans_lt hl),
    gR p hc ((le_add_of_nonneg_left (nL p)).trans_lt hl)⟩

end Erdos195
