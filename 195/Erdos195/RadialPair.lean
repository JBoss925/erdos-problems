module

public import Erdos195.ExactVote
public import Erdos195.RecordWindows

@[expose] public section
namespace Erdos195

/-- Both orders cross the same radial boundaries. -/
def RespectsBands (f : ℕ ≃ ℤ) (m : ℤ → ℕ) : Prop :=
  ∀ x y, f.symm x < f.symm y → m x ≤ m y

private theorem descending_bands (m : ℤ → ℕ) (fin : ∀ i, {x | m x ≤ i}.Finite) :
    ∃ f : ℕ ≃ ℤ, ∀ x y, f.symm x < f.symm y ↔
      m x < m y ∨ m x = m y ∧ (|y| < |x| ∨ |x| = |y| ∧ x < y) := by
  let r := fun x y => m x < m y ∨ m x = m y ∧ (|y| < |x| ∨ |x| = |y| ∧ x < y)
  have ord : StrictZOrder r := by
    constructor
    · intro x; unfold r; omega
    · intro x y z; unfold r; omega
    · intro x y; unfold r; omega
  exact ord.listing (fun x => (fin (m x)).subset (fun y h =>
    h.elim le_of_lt (fun e => e.1.le)))

/-- The lower two priorities suffice to constrain a merge. -/
def DigitPriority (g : ℕ ≃ ℤ) (m : ℤ → ℕ) : Prop :=
  ∀ (x y : ℤ) (n : ℕ) (q : ℤ), m x = m y → q%2 = 1 → x-y = 2^n*q →
    centeredDigit n x = 0 → g.symm x < g.symm y

private theorem digit_bands (m : ℤ → ℕ) (fin : ∀ i, {x | m x ≤ i}.Finite) :
    ∃ g : ℕ ≃ ℤ, DigitPriority g m ∧ RespectsBands g m ∧ (∀ a d, VotesAP g a d → m a < m (a+2*d)) ∧
      (∀ x : ℤ, centeredDigit 2 x = 0 → m x ≤ m (x+4) → g.symm x < g.symm (x+4)) := by
  obtain ⟨g,ord⟩ := shell_listing m (fun _ _ => 0) (fun _ _ => Or.inl rfl) fin
  have respects : RespectsBands g m := by
    intro x y lt
    obtain ⟨n,q,odd,h⟩ := split_step (d := y-x) (by
      have := g.symm.injective.ne_iff.mp lt.ne
      omega)
    simpa using (ord n x (y-x) q odd h (by simpa using lt)).1
  have priority : DigitPriority g m := by
    intro x y n q same odd eq digit
    have flip := centeredDigit_flip odd eq y
    rw [show y+(x-y) = x by omega, digit] at flip
    have ne : y ≠ x := by rintro rfl; omega
    by_contra! bad
    have u := ord n y (x-y) q odd eq (by
      rw [show y+(x-y) = x by omega]
      exact lt_of_le_of_ne bad (g.symm.injective.ne ne))
    rw [show y+(x-y) = x by omega] at u
    have := u.2 same.symm
    omega
  refine ⟨g,priority,respects,?_,?_⟩
  swap
  · intro x even le
    by_contra! rev
    have t := lt_of_le_of_ne rev (g.symm.injective.ne (by omega))
    have h := ord 2 (x+4) (-4) (-1) (by decide) (by decide) (by simpa using t)
    rw [show x+4 + -4 = x by omega] at h
    have u := h.2 (le_antisymm h.1 le)
    rw [centeredDigit_flip (q := 1) (by decide) (by decide),even] at u
    contradiction
  rintro a d ⟨p,q,_⟩
  obtain ⟨n,u,odd,h⟩ := split_step (d := d) (by rintro rfl; simp at p)
  rw [show a+2*d = a+d+d by omega] at q ⊢
  obtain ⟨l,e⟩ := ord n a d u odd h p
  obtain ⟨r,t⟩ := ord n (a+d) d u odd h q
  by_contra! rev
  have one := e (by omega)
  have two := t (by omega)
  rw [centeredDigit_flip odd h,one] at two
  contradiction

/-- Complementary listings with identical complete prefixes at all powers
of five. Every monotone four-term progression in the first moves inward
at the middle step and lies in one band. In the second it moves outward
and crosses a boundary. -/
theorem radial_pair_priorities :
    ∃ (f g : ℕ ≃ ℤ) (m : ℤ → ℕ),
      (∀ x i, m x ≤ i ↔ |x| < (5:ℤ)^(i+1)) ∧
      RespectsBands f m ∧ RespectsBands g m ∧
      (∀ a d, VotesAP f a d → |a+2*d| < |a+d| ∧ m a = m (a+3*d)) ∧
      (∀ a d, VotesAP g a d → |a+d| < |a+2*d| ∧ m a < m (a+2*d)) ∧
      VotesAP f 4 (-1) ∧ VotesAP g 0 4 ∧
      DigitPriority g m ∧
      ∀ x y, m x = m y → |y| < |x| → f.symm x < f.symm y := by
  let B := fun i : ℕ => (5:ℤ)^(i+1)
  have step (i : ℕ) : B (i+1) = 5*B i := by unfold B; rw [pow_succ,mul_comm]
  have pos (i : ℕ) : (i : ℤ) < B i := by
    induction i with
    | zero => decide
    | succ i ih => rw [step]; omega
  have mono : Monotone B := monotone_nat_of_le_succ fun i => by
    rw [step]; have := pos i; omega
  have ex (x : ℤ) : ∃ i, |x| < B i :=
    ⟨x.natAbs,by rw [← Int.natCast_natAbs]; exact pos _⟩
  let m (x : ℤ) := Nat.find (ex x)
  have up (x : ℤ) : |x| < B (m x) := Nat.find_spec (ex x)
  have cut (x : ℤ) (i : ℕ) : m x ≤ i ↔ |x| < B i :=
    ⟨fun l => (up x).trans_le (mono l),fun h => Nat.find_min' (ex x) h⟩
  have fin (i : ℕ) : {x | m x ≤ i}.Finite := by
    apply (Set.finite_Icc (-B i) (B i)).subset
    intro x hx
    exact abs_le.mp ((cut x i).mp hx).le
  have mag {x y : ℤ} (lt : m x < m y) : |x| < |y| :=
    (up x).trans_le (le_of_not_gt fun e => lt.not_ge ((cut y _).mpr e))
  obtain ⟨f,iso⟩ := descending_bands m fin
  obtain ⟨g,priority,rg,span,even⟩ := digit_bands m fin
  have rf : RespectsBands f m := fun x y h =>
    ((iso x y).mp h).elim le_of_lt (fun e => e.1.le)
  refine ⟨f,g,m,cut,rf,rg,?_,?_,?_,?_,priority,
    fun x y same lt => (iso x y).mpr (.inr ⟨same,.inl lt⟩)⟩
  · rintro a d ⟨p,q,r⟩
    have ab := rf _ _ p
    have bc := rf _ _ q
    have cd := rf _ _ r
    have nd : d ≠ 0 := by rintro rfl; simp at p
    have mid : m (a+d) = m (a+2*d) := by
      by_contra ne
      have lt := lt_of_le_of_ne bc ne
      have gap := mag lt
      have aa := (cut a _).mp ab
      have bb := up (a+d)
      have bound : m (a+3*d) ≤ m (a+d)+1 := by
        apply (cut _ _).mpr
        rw [step]
        simp only [abs_eq_max_neg] at aa bb ⊢
        omega
      have last := (iso _ _).mp r
      simp only [abs_eq_max_neg] at gap last
      omega
    have same : m a = m (a+d) := by
      by_contra ne
      have gap := mag (lt_of_le_of_ne ab ne)
      have cmp := (iso _ _).mp q
      simp only [abs_eq_max_neg] at gap cmp
      omega
    have last : m a = m (a+3*d) := by
      by_contra ne
      have gap := mag (show m a < m (a+3*d) by omega)
      have cmp := (iso _ _).mp q
      simp only [abs_eq_max_neg] at gap cmp
      omega
    refine ⟨?_,last⟩
    have cmp := (iso _ _).mp q
    have endp := (iso _ _).mp r
    simp only [abs_eq_max_neg] at cmp endp ⊢
    omega
  · intro a d h
    have gap := mag (span _ _ h)
    refine ⟨?_,span _ _ h⟩
    simp only [abs_eq_max_neg] at gap ⊢
    omega
  · have small (x : ℤ) (hx : |x| < 5) : m x = 0 :=
      Nat.eq_zero_of_le_zero ((cut x 0).mpr (by simpa [B] using hx))
    unfold VotesAP
    simp only [iso]
    norm_num [small 4 (by decide),small 3 (by decide),small 2 (by decide),small 1 (by decide)]

  · have z : m 0 = 0 := Nat.eq_zero_of_le_zero ((cut 0 0).mpr (by decide))
    have a : m 4 = 0 := Nat.eq_zero_of_le_zero ((cut 4 0).mpr (by decide))
    have b : m 8 = 1 := by
      have := (cut 8 1).mpr (by decide)
      have := (cut 8 0).not.mpr (by decide)
      omega
    have c : m 12 = 1 := by
      have := (cut 12 1).mpr (by decide)
      have := (cut 12 0).not.mpr (by decide)
      omega
    have mid : g.symm 4 < g.symm 8 := by
      by_contra! rev
      have := rg _ _ (lt_of_le_of_ne rev (g.symm.injective.ne (by decide)))
      omega
    exact ⟨even 0 (by decide) (by norm_num; omega),mid,even 8 (by decide) (by norm_num; omega)⟩

/-- Complementary listings with identical complete prefixes at all powers
of five. Every monotone four-term progression in the first moves inward
at the middle step and lies in one band. In the second it moves outward
and crosses a boundary. -/
theorem radial_pair :
    ∃ (f g : ℕ ≃ ℤ) (m : ℤ → ℕ),
      (∀ x i, m x ≤ i ↔ |x| < (5:ℤ)^(i+1)) ∧
      RespectsBands f m ∧ RespectsBands g m ∧
      (∀ a d, VotesAP f a d → |a+2*d| < |a+d| ∧ m a = m (a+3*d)) ∧
      (∀ a d, VotesAP g a d → |a+d| < |a+2*d| ∧ m a < m (a+2*d)) ∧
      VotesAP f 4 (-1) ∧ VotesAP g 0 4 := by
  obtain ⟨f,g,m,cut,rf,rg,h,k,a,b,_⟩ := radial_pair_priorities
  exact ⟨f,g,m,cut,rf,rg,h,k,a,b⟩

/-- The part of the closure law needed for outward block propagation. -/
def OutwardClosure (f : ℕ ≃ ℤ) : Prop :=
  ∀ x y : ℤ, |x| < |y| → f.symm (2*x-y) < f.symm x → f.symm x < f.symm y →
    f.symm (2*y-x) < f.symm y

theorem avoiding_outward_closure {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4) :
    OutwardClosure f :=
  fun _ _ _ l r => closed_three_ap_law avoid l r (by omega)

/-- All outward rank reversals can coexist, even for nonrecords. -/
theorem outward_closure_with_ap :
    ∃ f : ℕ ≃ ℤ, OutwardClosure f ∧ HasMonotoneAP f 4 := by
  obtain ⟨f,_,_,_,_,_,inward,_,ap,_⟩ := radial_pair
  refine ⟨f,?_,(hasMonotoneAP_four_iff f).mpr ⟨4,-1,by decide,ap⟩⟩
  intro x y gap l r
  have ne : x ≠ y := fun h => gap.ne (congrArg abs h)
  by_contra! rev
  have t := lt_of_le_of_ne rev (f.symm.injective.ne (by omega))
  have bad : VotesAP f (2*x-y) (y-x) := by
    unfold VotesAP
    rw [show 2*x-y+(y-x) = x by omega, show 2*x-y+2*(y-x) = y by omega,
      show 2*x-y+3*(y-x) = 2*y-x by omega]
    exact ⟨l,r,t⟩
  have h := (inward _ _ bad).1
  rw [show 2*x-y+(y-x) = x by omega, show 2*x-y+2*(y-x) = y by omega] at h
  exact gap.asymm h

end Erdos195
