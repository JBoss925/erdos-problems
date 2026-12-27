module

public import Erdos195.UpperBound
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- A strict total order on the integers, without a restriction on order type. -/
structure StrictZOrder (r : ℤ → ℤ → Prop) : Prop where
  irrefl : ∀ x : ℤ, ¬ r x x
  trans : ∀ x y z : ℤ, r x y → r y z → r x z
  trichot : ∀ x y : ℤ, x = y ∨ r x y ∨ r y x

/-- No increasing four-term arithmetic progression, allowing either sign of step. -/
def OrderAvoidsFour (r : ℤ → ℤ → Prop) : Prop :=
  ∀ a b : ℤ, r a b → r b (2*b-a) → r (2*b-a) (3*b-2*a) → False

/-- Counting strict predecessors realizes any such locally finite order as a listing. -/
theorem StrictZOrder.listing {r : ℤ → ℤ → Prop} (hr : StrictZOrder r)
    (fin : ∀ x : ℤ, {y : ℤ | r y x}.Finite) :
    ∃ f : ℕ ≃ ℤ, ∀ x y : ℤ, f.symm x < f.symm y ↔ r x y := by
  let rank := fun x => {y : ℤ | r y x}.ncard
  have growth (x y : ℤ) (h : r x y) : rank x < rank y := by
    apply Set.ncard_lt_ncard _ (fin y)
    exact ⟨fun z hz => hr.trans z x y hz h, fun sub => hr.irrefl x (sub h)⟩
  have inj : Function.Injective rank := by
    intro x y eq
    rcases hr.trichot x y with e|h|h
    · exact e
    · exact False.elim ((growth x y h).ne eq)
    · exact False.elim ((growth y x h).ne eq.symm)
  obtain ⟨f,iso⟩ := exists_equiv_order_iso_of_injective rank inj
  refine ⟨f,fun x y => (iso x y).trans ⟨?_,growth x y⟩⟩
  intro h
  rcases hr.trichot x y with e|g|g
  · subst x; exact False.elim (h.ne rfl)
  · exact g
  · exact False.elim (h.asymm (growth y x g))

/-- The order-theoretic formulation of the four-term answer. -/
theorem answer_four_iff_infinite_pred :
    Erdos195Answer 4 ↔ ∀ r : ℤ → ℤ → Prop, StrictZOrder r → OrderAvoidsFour r →
      ∃ x : ℤ, {y : ℤ | r y x}.Infinite := by
  rw [erdos195Answer_four_iff]
  constructor
  · intro ans r hr free
    by_contra! finite
    obtain ⟨f,iso⟩ := hr.listing finite
    apply (fourFree_symm_iff f).mp _ (ans f)
    exact fun a b x y z => free a b ((iso _ _).mp x) ((iso _ _).mp y) ((iso _ _).mp z)
  · intro obstruction f
    by_contra avoid
    have hr : StrictZOrder (fun a b => f.symm a < f.symm b) := by
      refine ⟨fun _ => lt_irrefl _, fun _ _ _ => lt_trans, ?_⟩
      intro x y
      rcases lt_trichotomy (f.symm x) (f.symm y) with h|h|h
      · exact .inr (.inl h)
      · exact .inl (f.symm.injective h)
      · exact .inr (.inr h)
    obtain ⟨x,hx⟩ := obstruction _ hr ((fourFree_symm_iff f).mpr avoid)
    exact hx ((Set.finite_Iio (f.symm x)).preimage f.symm.injective.injOn)

/-- Restrict the order to a two-sided arithmetic progression. -/
theorem StrictZOrder.affine {r : ℤ → ℤ → Prop} (hr : StrictZOrder r)
    (b m : ℤ) (hm : m ≠ 0) : StrictZOrder (fun i j => r (b+m*i) (b+m*j)) := by
  refine ⟨fun _ => hr.irrefl _,fun _ _ _ => hr.trans _ _ _,?_⟩
  intro x y
  exact (hr.trichot _ _).imp (fun eq => mul_left_cancel₀ hm (add_left_cancel eq)) id

theorem OrderAvoidsFour.affine {r : ℤ → ℤ → Prop} (free : OrderAvoidsFour r)
    (b m : ℤ) : OrderAvoidsFour (fun i j => r (b+m*i) (b+m*j)) := by
  intro i j
  have h := free (b+m*i) (b+m*j)
  rw [show 2*(b+m*j)-(b+m*i) = b+m*(2*j-i) by ring,
      show 3*(b+m*j)-2*(b+m*i) = b+m*(3*j-2*i) by ring] at h
  exact h

/-- Under the four-term answer, the points with infinitely many predecessors
escape every finite interval, by passing to a progression disjoint from it. -/
theorem infinitely_many_infinite_pred (ans : Erdos195Answer 4)
    {r : ℤ → ℤ → Prop} (hr : StrictZOrder r) (free : OrderAvoidsFour r) :
    {x : ℤ | {y : ℤ | r y x}.Infinite}.Infinite := by
  intro finite
  obtain ⟨l,lo⟩ := finite.bddBelow
  obtain ⟨u,hi⟩ := finite.bddAbove
  let m := |u|+|l|+2
  have ul := le_abs_self u
  have ll := neg_le_abs l
  have hu := abs_nonneg u
  have hl := abs_nonneg l
  have mp : 0 < m := by unfold m; omega
  obtain ⟨x,hx⟩ := answer_four_iff_infinite_pred.mp ans _ (hr.affine (u+1) m mp.ne')
    (free.affine (u+1) m)
  have inj : Function.Injective (fun i : ℤ => u+1+m*i) :=
    fun _ _ eq => mul_left_cancel₀ mp.ne' (add_left_cancel eq)
  have inf : {y : ℤ | r y (u+1+m*x)}.Infinite := fun fin =>
    hx (fin.preimage inj.injOn)
  have h := lo (show u+1+m*x ∈ {z : ℤ | {y : ℤ | r y z}.Infinite} from inf)
  have k := hi (show u+1+m*x ∈ {z : ℤ | {y : ℤ | r y z}.Infinite} from inf)
  rcases le_or_gt 0 x with pos|neg
  · have := Int.mul_nonneg mp.le pos
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show x ≤ -1 by omega) mp.le
    rw [mul_neg_one] at this
    unfold m at *
    omega

/-- Equivalent strengthening in every affine coset. Both the points and
their predecessors are counted by indices within that very coset. -/
theorem answer_four_iff_coset_infinite_pred :
    Erdos195Answer 4 ↔ ∀ r : ℤ → ℤ → Prop, StrictZOrder r → OrderAvoidsFour r →
      ∀ b m : ℤ, m ≠ 0 →
        {x : ℤ | {y : ℤ | r (b+m*y) (b+m*x)}.Infinite}.Infinite := by
  constructor
  · exact fun ans _ hr free b m hm =>
      infinitely_many_infinite_pred ans (hr.affine b m hm) (free.affine b m)
  · intro obs
    apply answer_four_iff_infinite_pred.mpr
    intro r hr free
    simpa [Set.Nonempty] using (obs r hr free 0 1 (by decide)).nonempty

end Erdos195
