module

public import Erdos195.BandInteraction

@[expose] public section
namespace Erdos195

/-- The two voters have disjoint exact progressions and identical complete
band prefixes. Every avoiding listing reverses a unanimous comparison
arbitrarily far out on the positive ray, even if all smaller comparisons
are left entirely free. -/
theorem radial_pair_no_merge :
    ∃ (f g : ℕ ≃ ℤ) (m : ℤ → ℕ),
      (∀ x i, m x ≤ i ↔ |x| < (5:ℤ)^(i+1)) ∧
      RespectsBands f m ∧ RespectsBands g m ∧
      (∀ a d, VotesAP f a d → ¬ VotesAP g a d) ∧
      VotesAP f 4 (-1) ∧ VotesAP g 0 4 ∧
      ∀ h : ℕ ≃ ℤ, ¬ HasMonotoneAP h 4 → ∀ A : ℤ,
        ∃ x y : ℤ, A ≤ x ∧ A ≤ y ∧ f.symm x < f.symm y ∧
          g.symm x < g.symm y ∧ h.symm y < h.symm x := by
  obtain ⟨f,g,m,cut,rf,rg,inside,outside,ap,bp,digit,desc⟩ := radial_pair_priorities
  refine ⟨f,g,m,cut,rf,rg,fun a d u v => (inside a d u).1.asymm (outside a d v).1,ap,bp,?_⟩
  intro h avoid A
  by_contra no
  have agree (x y : ℤ) (ax : A ≤ x) (ay : A ≤ y)
      (l : f.symm x < f.symm y) (r : g.symm x < g.symm y) : h.symm x < h.symm y :=
    lt_of_le_of_ne (le_of_not_gt fun e => no ⟨x,y,ax,ay,l,r,e⟩)
      (h.symm.injective.ne (f.symm.injective.ne_iff.mp l.ne))
  have lift (v : ℕ ≃ ℤ) (rv : RespectsBands v m) (x y : ℤ) (e : m x < m y) :
      v.symm x < v.symm y := by
    by_contra! back
    exact e.not_ge (rv y x (lt_of_le_of_ne back (v.symm.injective.ne
      (fun eq => e.ne (congrArg m eq.symm)))))
  have cross (x y : ℤ) (ax : A ≤ x) (ay : A ≤ y) (e : m x < m y) :=
    agree x y ax ay (lift f rf x y e) (lift g rg x y e)
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (10*|A|+100 : ℤ) (by decide : (1:ℤ)<5)
  let B : ℤ := 5^(i+1)
  have big : 10*|A|+100 < B := by unfold B; rw [pow_succ]; have := abs_nonneg A; omega
  let d := 2*(B/4)+1
  have nonneg := abs_nonneg A
  have ax := le_abs_self A
  have size : 2*B-4 ≤ 4*d ∧ 4*d ≤ 2*B+4 := by unfold d; omega
  have odd : d%2 = 1 := by unfold d; omega
  have top : ∀ x : ℤ, m x ≤ i+1 ↔ |x| < 5*B := by
    intro x
    rw [cut, pow_succ, mul_comm]
  have low : ∀ x : ℤ, m x ≤ i ↔ |x| < B := fun x => cut x i
  have band (x : ℤ) (lo : B ≤ x) (up : x < 5*B) : m x = i+1 := by
    have a := (top x).mpr (abs_lt.mpr (by omega))
    have b := (low x).not.mpr (by rw [abs_of_nonneg (by omega : 0 ≤ x)]; omega)
    omega
  have boundary (j : ℕ) (b : ℤ) (cutoff : ∀ x, m x ≤ j ↔ |x| < b)
      (x y : ℤ) (ax : A ≤ x) (pos : 0 ≤ x) (l : x < b) (r : b ≤ y) :
      h.symm x < h.symm y := by
    apply cross _ _ ax (by omega)
    have := (cutoff x).mpr (abs_lt.mpr (by omega))
    have := (cutoff y).not.mpr (by rw [abs_of_nonneg (by omega : 0 ≤ y)]; omega)
    omega
  obtain ⟨x,y,lo,up,rev,case⟩ := two_cut_dissent avoid (B := B) (C := 5*B)
    (fun x y u l r => boundary i B low x y (by omega) (by omega) l r)
    (fun x y u l r => boundary (i+1) (5*B) top x y (by omega) (by omega) l r)
    odd (by omega) (by omega) (by omega) (fun _ => 0) (fun _ => Or.inl rfl)
  have same := (band x (by omega) up).trans (band y lo (by omega)).symm
  apply rev.asymm
  apply agree x y (by omega) (by omega)
  · exact desc x y same (by simp only [abs_eq_max_neg]; omega)
  · rcases case with ⟨gap,bit⟩|⟨gap,bit⟩
    · exact digit x y 0 d same odd (by simpa using gap) bit
    · exact digit x y 1 d same odd (by simpa using gap) bit

end Erdos195
