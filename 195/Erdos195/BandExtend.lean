module

public import Erdos195.RadialPair

@[expose] public section
namespace Erdos195

/-- Band zero contains the integers of magnitude below five, including zero. -/
def radialIndex (x : ℤ) : ℕ := Nat.log 5 x.natAbs

theorem radialIndex_le (x : ℤ) (i : ℕ) :
    radialIndex x ≤ i ↔ |x| < (5:ℤ)^(i+1) := by
  by_cases h : x.natAbs = 0
  · have : x = 0 := by omega
    subst x
    simp [radialIndex,show (0:ℤ) < 5^(i+1) by positivity]
  unfold radialIndex
  rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (by decide) h, ← Int.natCast_natAbs]
  norm_cast

/-- With the first two terms inside one complete prefix, the next two
cannot go beyond the next band. The bound also covers opposite signs. -/
theorem radial_two_band_bound {a b : ℤ} {i : ℕ}
    (ha : radialIndex a ≤ i) (hb : radialIndex b ≤ i) :
    radialIndex (2*b-a) ≤ i+1 ∧ radialIndex (3*b-2*a) ≤ i+1 := by
  rw [radialIndex_le] at ha hb
  rw [radialIndex_le,radialIndex_le,pow_succ (5:ℤ) (i+1)]
  simp only [abs_eq_max_neg] at *
  omega

/-- Test one possible transition from a finite order p on band i to q on
band i+1. Only comparisons within these two bands use rank information.
The first anchor is allowed to be anywhere in the complete inner prefix. -/
def RadialTransition (i : ℕ) (p q : ℤ → ℕ) : Prop :=
  ∀ a b c d : ℤ, radialIndex a ≤ i → radialIndex b = i →
    i ≤ radialIndex c → radialIndex c ≤ radialIndex d → radialIndex d ≤ i+1 →
    c = 2*b-a → d = 3*b-2*a →
    (radialIndex a = i → p a < p b) →
    (radialIndex c = i → p b < p c) →
    (radialIndex c = i → radialIndex d = i → p c < p d) →
    (radialIndex c = i+1 → q c < q d) → False

/-- Exact constructive criterion for preservation of every power-five cut.
Orders on earlier bands play no part in testing a proposed next band
once the preceding band order has been fixed. -/
theorem radial_path_iff :
    (∃ f : ℕ ≃ ℤ, RespectsBands f radialIndex ∧ ¬ HasMonotoneAP f 4) ↔
    ∃ q : ℕ → ℤ → ℕ,
      (∀ i, Set.InjOn (q i) {x | radialIndex x = i}) ∧
      ∀ i, RadialTransition i (q i) (q (i+1)) := by
  constructor
  · rintro ⟨f,bands,avoid⟩
    have cmp (x y : ℤ) (le : radialIndex x ≤ radialIndex y)
        (same : radialIndex x = radialIndex y → f.symm x < f.symm y) :
        f.symm x < f.symm y := by
      by_cases e : radialIndex x = radialIndex y
      · exact same e
      by_contra! rev
      have ne : y ≠ x := fun h => e (congrArg radialIndex h.symm)
      exact e (le_antisymm le (bands y x (lt_of_le_of_ne rev (f.symm.injective.ne ne))))
    refine ⟨fun _ => f.symm,fun _ => f.symm.injective.injOn,?_⟩
    rintro i a b c d ha hb hc hcd hd rfl rfl ab bc cd tail
    apply (fourFree_symm_iff f).mpr avoid a b
    · exact cmp _ _ (by omega) (fun h => ab (h.trans hb))
    · exact cmp _ _ (by omega) (fun h => bc (h.symm.trans hb))
    · apply cmp _ _ hcd
      intro h
      by_cases u : radialIndex (2*b-a) = i
      · exact cd u (h.symm.trans u)
      exact tail (by omega)
  · rintro ⟨q,inj,step⟩
    let r (x y : ℤ) := radialIndex x < radialIndex y ∨
      radialIndex x = radialIndex y ∧ q (radialIndex x) x < q (radialIndex x) y
    have ord : StrictZOrder r := by
      constructor
      · intro x
        simp [r]
      · rintro x y z (l|⟨e,l⟩) (u|⟨h,u⟩)
        · exact .inl (l.trans u)
        · exact .inl (l.trans_eq h)
        · exact .inl (e.trans_lt u)
        · rw [← e] at u
          exact .inr ⟨e.trans h,l.trans u⟩
      · intro x y
        rcases lt_trichotomy (radialIndex x) (radialIndex y) with l|e|l
        · exact .inr (.inl (.inl l))
        · rcases lt_trichotomy (q (radialIndex x) x) (q (radialIndex x) y) with h|h|h
          · exact .inr (.inl (.inr ⟨e,h⟩))
          · exact .inl (inj _ (show radialIndex x = radialIndex x from rfl) e.symm h)
          · rw [e] at h
            exact .inr (.inr (.inr ⟨e.symm,h⟩))
        · exact .inr (.inr (.inl l))
    have bound {x y : ℤ} (h : r x y) : radialIndex x ≤ radialIndex y :=
      h.elim le_of_lt fun e => e.1.le
    have finite (x : ℤ) : {y | r y x}.Finite := by
      let B := (5:ℤ)^(radialIndex x+1)
      apply (Set.finite_Icc (-B) B).subset
      intro y h
      exact abs_le.mp ((radialIndex_le y _).mp (bound h)).le
    obtain ⟨f,iso⟩ := ord.listing finite
    have local_lt {x y : ℤ} {i : ℕ} (h : r x y) (hx : radialIndex x = i)
        (hy : radialIndex y = i) : q i x < q i y := by
      rcases h with l|⟨_,l⟩
      · omega
      rwa [hx] at l
    refine ⟨f,fun x y h => bound ((iso x y).mp h),(fourFree_symm_iff f).mp ?_⟩
    intro a b ab bc cd
    have l := (iso _ _).mp ab
    have h := (iso _ _).mp bc
    have t := (iso _ _).mp cd
    have last := (radial_two_band_bound (bound l) le_rfl).2
    exact step (radialIndex b) _ _ _ _ (bound l) rfl (bound h) (bound t) last rfl rfl
      (fun ha => local_lt l ha rfl) (fun hc => local_lt h rfl hc)
      (fun hc hd => local_lt t hc hd) (fun hc => local_lt t hc (le_antisymm last (hc ▸ bound t)))

/-- To test whether any next order works for this transition alone,
one can use descending magnitude. Every comparison requested from
the next band points inward, since its previous term lies inside the cut.
This does not guarantee that the next band itself admits a successor. -/
theorem radial_descending_successor {i : ℕ} {p q r : ℤ → ℕ}
    (ok : RadialTransition i p q)
    (down : ∀ x y, radialIndex x = i+1 → radialIndex y = i+1 →
      |x| < |y| → r y < r x) : RadialTransition i p r := by
  intro a b c d ha hb hc le hd e g ab bc cd tail
  apply ok a b c d ha hb hc le hd e g ab bc cd
  intro high
  have lb := (radialIndex_le b i).mp hb.le
  have lc := (radialIndex_le c i).not.mp (by omega)
  have growth : |c| < |d| := by
    simp only [abs_eq_max_neg] at lb lc ⊢
    omega
  exact False.elim ((tail high).asymm (down c d high (by omega) growth))

/-- A new prefix may replace an old one if the final band orders agree.
All transitions at and after the splice then transfer unchanged. -/
theorem radial_path_splice (p q : ℕ → ℤ → ℕ) (k : ℕ)
    (before : ∀ i < k, RadialTransition i (p i) (p (i+1)))
    (after : ∀ i, k ≤ i → RadialTransition i (q i) (q (i+1)))
    (same : ∀ x y, radialIndex x = k → radialIndex y = k →
      (p k x < p k y ↔ q k x < q k y)) :
    ∀ i, RadialTransition i (if i ≤ k then p i else q i)
      (if i+1 ≤ k then p (i+1) else q (i+1)) := by
  intro i
  rcases lt_trichotomy i k with h|h|h
  · rw [ite_eq_left h.le,ite_eq_left (show i+1 ≤ k by omega)]
    exact before i h
  · subst i
    rw [ite_eq_left le_rfl,ite_eq_right (by omega : ¬ k+1 ≤ k)]
    intro a b c d ha hb hc le hd e g ab bc cd tail
    exact after k le_rfl a b c d ha hb hc le hd e g
      (fun u => (same _ _ u hb).mp (ab u)) (fun u => (same _ _ hb u).mp (bc u))
      (fun u v => (same _ _ u v).mp (cd u v)) tail
  · rw [ite_eq_right (by omega : ¬ i ≤ k),ite_eq_right (by omega : ¬ i+1 ≤ k)]
    exact after i h.le

end Erdos195
