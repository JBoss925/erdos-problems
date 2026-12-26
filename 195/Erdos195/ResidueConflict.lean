module

public import Erdos195.LeadingPair
public import Erdos195.ResidueCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A gap below √2 fails in the induced order on qℤ+r. -/
def CosetGapFailure (f : ℕ ≃ ℤ) (q r : ℤ) : Prop :=
  ∃ g : ℕ ≃ ℤ, (∀ x y, g.symm x < g.symm y ↔ f.symm (q*x+r) < f.symm (q*y+r)) ∧
    ∃ P Q N K : ℕ, 0 < Q ∧ P ^ 2 < 2 * Q ^ 2 ∧ ¬ ∃ n, WeightedCrossGap g N K n P Q

private theorem induced_avoids {f g : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {q r : ℤ} (hq : q ≠ 0)
    (iso : ∀ x y, g.symm x < g.symm y ↔ f.symm (q*x+r) < f.symm (q*y+r)) :
    ¬ HasMonotoneAP g 4 := by
  obtain ⟨h,hh,sub⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hq r
  rw [hasMonotoneAP_equiv_iff_rank g (by decide)]
  rw [hasMonotoneAP_equiv_iff_rank h (by decide)] at hh
  rintro ⟨z,d,hd,step⟩
  exact hh ⟨z,d,hd,fun j hj => (sub _ _).mpr ((iso _ _).mp (step j hj))⟩

private theorem center_fill {m t r u x : ℤ} (hm : 0 < m)
    (ht : 2*|u| + |r| < |t|) (hx : |x| ≤ |t|) :
    4*|2*m*x+r| ≤ 11*|2*m*t+u| := by
  have h := abs_add_le (2*m*x) r
  have h' : |2*m*t| ≤ |2*m*t+u| + |u| := by simpa using abs_sub (2*m*t+u) u
  rw [abs_mul, abs_of_pos (by omega : 0 < 2*m)] at h h'
  have h1 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*m by omega)
  have h2 := mul_le_mul_of_nonneg_right (show 2 ≤ 2*m by omega) (abs_nonneg t)
  linarith [abs_nonneg u, abs_nonneg r]

private theorem reflected_size {t e z x T : ℤ} {K P Q : ℕ}
    (hQ : 0 < Q) (hT : K ≤ T)
    (ht : T < |t|) (he : 0 ≤ e ∧ e ≤ 1) (hx : |t| < |x|)
    (hz : ((10*P+10 : ℕ) : ℤ)*|x| < |z|) :
    T < |2*t+e-z| ∧ (P : ℤ)*|2*t+e-x| + K < (Q : ℤ)*|2*t+e-z| := by
  have hd : |2*t+e| ≤ 2*|t|+1 := by simp only [abs_eq_max_neg]; omega
  have ha : |z| ≤ |2*t+e| + |2*t+e-z| := by simpa using abs_sub (2*t+e) (2*t+e-z)
  have hb := abs_sub (2*t+e) x
  push_cast at hz
  have h := mul_le_mul_of_nonneg_left (show |2*t+e-x| ≤ 4*|x| by omega)
    (Nat.cast_nonneg (α := ℤ) P)
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℤ) P) (abs_nonneg x)
  refine ⟨by linarith, lt_of_lt_of_le ?_ (le_mul_of_one_le_left (abs_nonneg _) (by omega))⟩
  linarith

/-- Inside one parity, failures at odd index are impossible. At even
index they cannot occur on both sides of the split modulo four. -/
theorem residue_failure_conflict {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ m r s : ℤ, 0 < m → r%2 = a%2 → s%2 = a%2 →
      ((m%2 = 1 ∧ r = s) ∨ (m%2 = 0 ∧ r%4 ≠ s%4)) →
      CosetGapFailure f (2*m) r → ¬ CosetGapFailure f (2*m) s := by
  obtain ⟨a,centers⟩ := residue_center hno hQ hPQ miss
  refine ⟨a,?_⟩
  rintro m r s hm hr hs split ⟨g,ig,U,V,M,H,hV,hUV,mg⟩ other
  have hg := induced_avoids hno (by omega) ig
  obtain ⟨p,pairs⟩ := leading_pair hg hV hUV mg
  have choose : ∃ (h : ℕ ≃ ℤ) (q T : ℤ) (A B J : ℕ), 0 < B ∧ (J : ℤ) ≤ T ∧
      (∀ x y, h.symm x < h.symm y ↔ f.symm (2*m*x+s) < f.symm (2*m*y+s)) ∧
      (∀ y : ℤ, y%2 ≠ q%2 → T < |y| → ∀ x : ℤ, x%2 = q%2 →
        (A : ℤ)*|x|+J < (B : ℤ)*|y| → h.symm x < h.symm y) ∧
      (m%2 = 1 → h = g) := by
    by_cases odd : m%2 = 1
    · obtain ⟨q,T,hT,ord⟩ := root_parity_precedence hg hV hUV mg
      have eq : s = r := by omega
      exact ⟨g,q,T,U,V,H,hV,hT,eq.symm ▸ ig,ord,fun _ => rfl⟩
    obtain ⟨h,ih,A,B,I,J,hB,hAB,mh⟩ := other
    obtain ⟨q,T,hT,ord⟩ := root_parity_precedence (induced_avoids hno (by omega) ih) hB hAB mh
    exact ⟨h,q,T,A,B,J,hB,hT,ih,ord,fun h => (odd h).elim⟩
  obtain ⟨h,q,T,A,B,J,hB,hT,ih,ord,same⟩ := choose
  obtain ⟨L,work⟩ := pairs (10*A+10)
  let e := if m%2 = 1 then 1 else (p+q+1)%2
  have he : 0 ≤ e ∧ e ≤ 1 := by unfold e; split <;> omega
  let u := m*e+(r+s)/2
  have hu : u%2 ≠ a%2 := by
    unfold u
    rcases split with ho|ho
    · simp only [e,ite_eq_left ho.1,mul_one]; omega
    · rw [Int.add_emod,Int.mul_emod,ho.1]; omega
  obtain ⟨t,ht,sym,full⟩ := centers m u hm hu (max (max T L) (2*|u|+|r|))
  let b := 2*m*t+u
  let E := fun x => f.symm (2*m*x+r) < f.symm b
  have par (x : ℤ) : (2*m*x+r)%2 = a%2 := by rw [mul_assoc]; omega
  have fill (x : ℤ) (hx : |x| ≤ |t|) : E x :=
    full _ (par x) (center_fill hm (by omega) hx)
  have before (x y : ℤ) (ex : E x) (ey : ¬ E y) : g.symm x < g.symm y :=
    (ig x y).mpr (ex.trans_le (le_of_not_gt ey))
  have out : ∃ x, ¬ E x := by
    by_contra! allE
    have hi : (Finset.range (f.symm b+1)).card ≤ (Finset.range (f.symm b)).card := by
      apply Finset.card_le_card_of_injOn (fun i : ℕ => f.symm (2*m*i+r))
      · intro i _
        exact Finset.mem_range.mpr (allE i)
      · intro i _ j _ eq
        have h1 := add_right_cancel (f.symm.injective eq)
        exact_mod_cast mul_left_cancel₀ (by omega : 2*m ≠ 0) h1
    simp at hi
  have hl : (L : ℤ) ≤ |t| := by omega
  obtain ⟨z,x,ez,ex,pz,px,gap⟩ := work t.natAbs (by exact_mod_cast (show (L : ℤ) ≤ ↑t.natAbs by simpa using hl))
    E (by simpa using fill) before out
  have hx : |t| < |x| := lt_of_not_ge (fun le => ex (fill x le))
  have pq : m%2 = 1 → p%2 = q%2 := by
    intro odd
    by_contra ne
    have gt : T < |z| ∧ (A : ℤ)*|x|+J < |z| := by
      push_cast at gap
      have := mul_nonneg (Nat.cast_nonneg (α := ℤ) A) (abs_nonneg x)
      have : T < |x| := by omega
      constructor <;> linarith
    have rev := ord z (by omega) gt.1 x (by omega)
      (gt.2.trans_le (le_mul_of_one_le_left (abs_nonneg _) (by omega)))
    rw [same odd] at rev
    exact (before z x ez ex).asymm rev
  have de : e%2 = (p+q+1)%2 := by unfold e; split <;> omega
  have reflect (y : ℤ) : 2*b-(2*m*y+r) = 2*m*(2*t+e-y)+s := by
    have eq : 2*((r+s)/2) = r+s := by omega
    unfold b u
    linarith
  have early := sym _ (par z) ez
  change f.symm (2*b-_) < f.symm b at early
  rw [reflect] at early
  obtain ⟨big,ineq⟩ := reflected_size hB hT (by omega : T < |t|) he hx gap
  have rev := ord (2*t+e-z) (by omega) big (2*t+e-x) (by omega) ineq
  have late := ((ih _ _).mp rev).trans early
  rw [← reflect] at late
  have back := sym _ (by unfold b; rw [mul_assoc 2 m x]; omega) late
  apply ex
  change f.symm (2*b-(2*b-_)) < f.symm b at back
  simpa [E] using back

end Erdos195
