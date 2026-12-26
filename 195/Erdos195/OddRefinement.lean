module

public import Erdos195.ResidueConflict
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Odd-index refinement preserves the failed ratio, with possibly larger
prefix and additive slack in the refined coordinates. -/
theorem odd_refinement_miss {f g : ℕ ≃ ℤ} {m r : ℤ} (odd : m%2 = 1)
    (iso : ∀ x y, g.symm x < g.symm y ↔ f.symm (m*x+r) < f.symm (m*y+r))
    {P Q N K : ℕ} (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ T H, ¬ ∃ n, WeightedCrossGap g T H n P Q := by
  by_contra! gaps
  obtain ⟨n,a,b,x,y,ha,hb,hx,hy,rest⟩ :=
    lift_coset_crossGap (by omega : m ≠ 0) iso gaps N K
  have par (u v : ℤ) (hu : 2*m ∣ u-r) (hv : 2*m ∣ v-(m+r)) : u%2 ≠ v%2 := by
    have h1 : 2 ∣ u-r := dvd_trans (dvd_mul_right 2 m) hu
    have h2 : 2 ∣ v-(m+r) := dvd_trans (dvd_mul_right 2 m) hv
    omega
  exact miss ⟨n,a,b,x,y,par _ _ ha hb,par _ _ hx hy,rest⟩

/-- Every failing affine class has failures in every odd-index subcoset. -/
theorem CosetGapFailure.refine_odd {f : ℕ ≃ ℤ} {q r m : ℤ}
    (bad : CosetGapFailure f q r) (odd : m%2 = 1) (s : ℤ) :
    CosetGapFailure f (q*m) (q*s+r) := by
  obtain ⟨g,iso,P,Q,N,K,hQ,hPQ,miss⟩ := bad
  obtain ⟨h,sub⟩ := exists_equiv_order_iso_of_injective (fun x => g.symm (m*x+s))
    (fun x y eq => mul_left_cancel₀ (by omega : m ≠ 0) (add_right_cancel (g.symm.injective eq)))
  obtain ⟨T,H,fail⟩ := odd_refinement_miss odd sub miss
  refine ⟨h,?_,P,Q,T,H,hQ,hPQ,fail⟩
  intro x y
  have eq (z : ℤ) : q*(m*z+s)+r = q*m*z+(q*s+r) := by ring
  simpa only [eq] using (sub x y).trans (iso _ _)

/-- At fixed even scale d, a single side modulo four contains all
failures in the selected parity, simultaneously over all odd multipliers. -/
theorem uniform_residue_conflict {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ d : ℤ, 0 < d → ∃ c : ℤ, c%2 = a%2 ∧
      ∀ u r : ℤ, 0 < u → u%2 = 1 → r%2 = a%2 →
        CosetGapFailure f (4*d*u) r → r%4 = c%4 := by
  obtain ⟨a,conflict⟩ := residue_failure_conflict hno hQ hPQ miss
  refine ⟨a,?_⟩
  intro d hd
  by_cases ex : ∃ v c : ℤ, 0 < v ∧ v%2 = 1 ∧ c%2 = a%2 ∧ CosetGapFailure f (4*d*v) c
  · obtain ⟨v,c,hv,ov,hc,bc⟩ := ex
    refine ⟨c,hc,?_⟩
    intro u r hu ou hr br
    by_contra ne
    have h1 := br.refine_odd ov 0
    have h2 := bc.refine_odd ou 0
    rw [mul_zero,zero_add,show 4*d*u*v = 2*(2*(d*u*v)) by ring] at h1
    rw [mul_zero,zero_add,show 4*d*v*u = 2*(2*(d*u*v)) by ring] at h2
    exact conflict _ _ _ (by positivity) hr hc (Or.inr ⟨by omega,ne⟩) h1 h2
  exact ⟨a,rfl,fun u r hu ou hr br => (ex ⟨u,r,hu,ou,hr,br⟩).elim⟩

/-- In original ranks and magnitudes, all members of any finite family
of odd-index classes exhibit directed inversions at every late cut.
The early parity is common to all classes and all factors. -/
theorem simultaneous_odd_inversions {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {N K P Q : ℕ} (hQ : 0 < Q) (hPQ : P ^ 2 < 2 * Q ^ 2)
    (miss : ¬ ∃ n, WeightedCrossGap f N K n P Q) :
    ∃ a : ℤ, ∀ (C : ℕ) (S : Finset (ℤ × ℤ)), ∃ L : ℕ, ∀ n ≥ L,
      ∀ p ∈ S, p.1%2 = 1 → ∃ z x : ℤ, p.1 ∣ z-p.2 ∧ p.1 ∣ x-p.2 ∧
        z%2 = a%2 ∧ x%2 ≠ a%2 ∧ f.symm z ≤ n ∧ n < f.symm x ∧ (C : ℤ)*|x| < |z| := by
  classical
  obtain ⟨a,T,hT,ord⟩ := root_parity_precedence hno hQ hPQ miss
  refine ⟨a,?_⟩
  intro C S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S _ ih =>
    obtain ⟨L,hl⟩ := ih
    obtain ⟨m,r⟩ := p
    by_cases odd : m%2 = 1
    · have hm : m ≠ 0 := by omega
      obtain ⟨g,hg,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno hm r
      obtain ⟨U,V,fail⟩ := odd_refinement_miss odd iso miss
      obtain ⟨b,pair⟩ := leading_pair hg hQ hPQ fail
      let D : ℕ := C+P+1
      obtain ⟨W,work⟩ := pair (D+1)
      let R := W+(D+1)*r.natAbs+T.natAbs
      let F := fun x => f.symm (m*x+r)
      let B := (Finset.Icc (-(R : ℤ)) (R : ℤ)).sup F
      refine ⟨max L B,?_⟩
      intro n hn p hp ho
      rcases Finset.mem_insert.mp hp with rfl|mem
      · let E := fun x => F x ≤ n
        have full (x : ℤ) (hx : |x| ≤ (R : ℤ)) : E x :=
          le_trans (Finset.le_sup (f := F) (Finset.mem_Icc.mpr (abs_le.mp hx)))
            (le_trans (le_max_right L B) hn)
        have out : ∃ x, ¬ E x := by
          by_contra! allE
          have card : (Finset.range (n+2)).card ≤ (Finset.range (n+1)).card := by
            apply Finset.card_le_card_of_injOn (fun i : ℕ => F i)
            · exact fun i _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (allE i))
            · intro i _ j _ eq
              exact_mod_cast mul_left_cancel₀ hm (add_right_cancel (f.symm.injective eq))
          simp at card
        obtain ⟨z,x,ez,ex,pz,px,gap⟩ := work R (by unfold R; omega) E full
          (fun u v eu ev => (iso _ _).mpr (lt_of_le_of_lt eu (lt_of_not_ge ev))) out
        have far : (R : ℤ) < |x| := lt_of_not_ge (fun h => ex (full x h))
        unfold R at far
        push_cast at far gap
        have low := abs_sub (m*z+r) r
        rw [add_sub_cancel_right,abs_mul] at low
        have high := abs_add_le (m*x) r
        rw [abs_mul] at high
        have scaled := mul_lt_mul_of_pos_left gap (abs_pos.mpr hm)
        have dom := le_mul_of_one_le_left (abs_nonneg x) (show 1 ≤ |m| from abs_pos.mpr hm)
        have err := mul_nonneg (Nat.cast_nonneg (α := ℤ) D) (abs_nonneg r)
        have total : (D : ℤ)*|m*x+r| + T < |m*z+r| := by
          linarith [mul_le_mul_of_nonneg_left high (Nat.cast_nonneg (α := ℤ) D),
            le_abs_self T, abs_nonneg r]
        have opp : (m*z+r)%2 ≠ (m*x+r)%2 := by
          rw [Int.add_emod, Int.add_emod (m*x), Int.mul_emod, Int.mul_emod m x, odd, one_mul, one_mul]
          omega
        have lead : (m*z+r)%2 = a%2 := by
          by_contra wrong
          have dp : (P : ℤ) ≤ D := by unfold D; omega
          have lt : (P : ℤ)*|m*x+r|+K < |m*z+r| := by
            linarith [mul_le_mul_of_nonneg_right dp (abs_nonneg (m*x+r))]
          have rev := ord _ wrong (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) D) (abs_nonneg (m*x+r))]) (m*x+r) (by omega)
            (lt.trans_le (le_mul_of_one_le_left (abs_nonneg _) (by omega)))
          exact ex (rev.le.trans ez)
        refine ⟨m*z+r,m*x+r,⟨z,by simp⟩,⟨x,by simp⟩,lead,by omega,ez,lt_of_not_ge ex,?_⟩
        have dc : (C : ℤ) ≤ D := by unfold D; omega
        linarith [mul_le_mul_of_nonneg_right dc (abs_nonneg (m*x+r))]
      · exact hl n (by omega) p mem ho
    · refine ⟨L,?_⟩
      intro n hn p hp ho
      rcases Finset.mem_insert.mp hp with rfl|mem
      · exact (odd ho).elim
      · exact hl n hn p mem ho

end Erdos195
