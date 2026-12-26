module

public import Erdos195.ParityCenter

@[expose] public section

namespace Erdos195

/-- The earlier points of parity a are closed under reflection in b. -/
def PrefixSymmetric (f : ℕ ≃ ℤ) (a b : ℤ) : Prop :=
  ∀ x : ℤ, x%2 = a%2 → f.symm x < f.symm b → f.symm (2*b-x) < f.symm b

/-- At the late end of a factor-four inversion in the trailing parity,
the leading prefix is fully symmetric. The earlier outer point supplies
all nearby leading values, while the AP law supplies distant reflections. -/
theorem full_reflection_of_order {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {K : ℕ} {a T : ℤ}
    (hT : K ≤ T)
    (order : ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∀ x : ℤ, x%2 = a%2 → 11*|x|+K < 10*|b| → f.symm x < f.symm b)
    {b q : ℤ} (hb : b%2 ≠ a%2) (hq : q%2 = b%2) (big : T < |b|)
    (wide : 4*|b| ≤ |q|) (qb : f.symm q < f.symm b) :
    PrefixSymmetric f a b ∧ ∀ x : ℤ, x%2 = a%2 → |x| ≤ 3*|b| → f.symm x < f.symm b := by
  have fill (x : ℤ) (hx : x%2 = a%2) (sm : |x| ≤ 3*|b|) : f.symm x < f.symm b :=
    (order q (by omega) (by omega) x hx (by omega)).trans qb
  refine ⟨?_,fill⟩
  intro x hx xb
  by_cases far : 3*|b| ≤ 2*|x-b|
  · exact parity_reflection hno hT order hb big hx xb far
  apply fill _ (by omega)
  simp only [abs_eq_max_neg] at far ⊢
  omega

/-- At the late end of a factor-four inversion in the trailing parity,
the leading prefix is fully symmetric. The earlier outer point supplies
all nearby leading values, while the AP law supplies distant reflections. -/
theorem full_reflection {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a T : ℤ, 0 ≤ T ∧ ∀ b q : ℤ, b%2 ≠ a%2 → q%2 = b%2 → T < |b| →
      4*|b| ≤ |q| → f.symm q < f.symm b →
      PrefixSymmetric f a b ∧ ∀ x : ℤ, x%2 = a%2 → |x| ≤ 3*|b| → f.symm x < f.symm b := by
  obtain ⟨a,T,hT,order⟩ := parity_precedence hno miss
  exact ⟨a,T,by omega,fun _ _ hb hq big wide qb =>
    full_reflection_of_order hno hT order hb hq big wide qb⟩

/-- The set of points in the earlier prefix in the indicated parity. -/
def parityPrefix (f : ℕ ≃ ℤ) (a b : ℤ) : Finset ℤ :=
  ((Finset.range (f.symm b)).image f).filter fun x => x%2 = a%2

theorem mem_parityPrefix {f : ℕ ≃ ℤ} {a b x : ℤ} :
    x ∈ parityPrefix f a b ↔ f.symm x < f.symm b ∧ x%2 = a%2 := by
  simp only [parityPrefix,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,he⟩
    exact ⟨by simpa using hi,he⟩
  · exact fun h => ⟨⟨f.symm x,h.1,f.apply_symm_apply _⟩,h.2⟩

/-- Reflection interchanges the two children modulo four. Thus the
leading prefix contains exactly as many points of each child. -/
theorem PrefixSymmetric.balanced {f : ℕ ≃ ℤ} {a b : ℤ}
    (symm : PrefixSymmetric f a b) (hb : b%2 ≠ a%2) :
    let S := parityPrefix f a b
    (S.filter fun x => x%4 = a%4).card = (S.filter fun x => x%4 ≠ a%4).card := by
  apply Finset.card_bij (fun x _ => 2*b-x)
  · intro x hx
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hx
    obtain ⟨lt,hp⟩ := mem_parityPrefix.mp h
    exact Finset.mem_filter.mpr ⟨mem_parityPrefix.mpr ⟨symm x hp lt,by omega⟩,by omega⟩
  · intro x _ y _ e
    omega
  · intro y hy
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hy
    obtain ⟨lt,hp⟩ := mem_parityPrefix.mp h
    exact ⟨2*b-y,Finset.mem_filter.mpr
      ⟨mem_parityPrefix.mpr ⟨symm y hp lt,by omega⟩,by omega⟩,by omega⟩

theorem PrefixSymmetric.even_card {f : ℕ ≃ ℤ} {a b : ℤ}
    (symm : PrefixSymmetric f a b) (hb : b%2 ≠ a%2) :
    Even (parityPrefix f a b).card := by
  have eq := Finset.card_filter_add_card_filter_not (s := parityPrefix f a b) (fun x => x%4 = a%4)
  have bal := symm.balanced hb
  exact ⟨_,(congrArg (fun n => _ + n) bal).trans eq |>.symm⟩

end Erdos195
