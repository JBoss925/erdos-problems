module

public import Erdos195.DyadicShell
public import Erdos195.InfinitePred
public import Erdos195.BitOrder
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

private theorem centered_eq {x y : ℤ} {n : ℕ} (dvd : (2 : ℤ)^n ∣ y-x) :
    centeredDigit n x = centeredDigit n y ↔ (2 : ℤ)^(n+1) ∣ y-x := by
  obtain ⟨u,h⟩ := dvd
  have e : 2*y+2^n = 2*x+2^n+2^(n+1)*u := by
    rw [show y = x+2^n*u by omega,pow_succ]; ring
  unfold centeredDigit
  rw [e,Int.add_mul_ediv_left _ _ (by positivity),h,pow_succ,
    mul_dvd_mul_iff_left (by positivity : (2 : ℤ)^n ≠ 0)]
  omega

private def byDigit (b : ℕ → ℤ) (x y : ℤ) :=
  ∃ n : ℕ, (2 : ℤ)^n ∣ y-x ∧ centeredDigit n x = b n ∧ centeredDigit n y ≠ b n

private theorem digit_index {b : ℕ → ℤ} {x y : ℤ} (h : byDigit b x y)
    {n : ℕ} (dvd : (2 : ℤ)^n ∣ y-x) (diff : centeredDigit n x ≠ centeredDigit n y) :
    centeredDigit n x = b n := by
  obtain ⟨j,hj,a,c⟩ := h
  rcases lt_trichotomy n j with l|e|l
  · exact False.elim (diff ((centered_eq dvd).mpr ((pow_dvd_pow _ l).trans hj)))
  · exact e.symm ▸ a
  · exact False.elim (c (((centered_eq hj).mpr ((pow_dvd_pow _ l).trans dvd)).symm.trans a))

private theorem byDigit_order (b : ℕ → ℤ) (bits : ∀ n, b n = 0 ∨ b n = 1) :
    StrictZOrder (byDigit b) := by
  constructor
  · rintro x ⟨_,_,e,ne⟩
    exact ne e
  · rintro x y z ⟨i,di,xi,yi⟩ ⟨j,dj,yj,zj⟩
    have sum : z-x = z-y+(y-x) := by omega
    rcases lt_trichotomy i j with h|h|h
    · have d := (pow_dvd_pow (2 : ℤ) h.le).trans dj
      have e := (centered_eq d).mpr ((pow_dvd_pow _ h).trans dj)
      exact ⟨i,sum.symm ▸ dvd_add d di,xi,fun eq => yi (e.trans eq)⟩
    · subst i; exact False.elim (yi yj)
    · have d := (pow_dvd_pow (2 : ℤ) h.le).trans di
      have e := (centered_eq d).mpr ((pow_dvd_pow _ h).trans di)
      exact ⟨j,sum.symm ▸ dvd_add dj d,e.trans yj,zj⟩
  · intro x y
    by_cases eq : x = y
    · exact .inl eq
    let n := padicValInt 2 (y-x)
    have d : (2 : ℤ)^n ∣ y-x := padicValInt_dvd (p := 2) _
    have ne : centeredDigit n x ≠ centeredDigit n y := by
      intro e
      have := (padicValInt_dvd_iff (p := 2) (n+1) (y-x)).mp ((centered_eq d).mp e)
      unfold n at this
      omega
    by_cases e : centeredDigit n x = b n
    · exact .inr (.inl ⟨n,d,e,fun h => ne (e.trans h.symm)⟩)
    · have := bits n
      refine .inr (.inr ⟨n,by rw [← neg_sub y x]; exact dvd_neg.mpr d,?_,e⟩)
      unfold centeredDigit at *
      omega

/-- Any sequence of bounded shells and any choice of preferred centered
bits gives a listing. At step 2^n times an odd number the first digit
that changes is exactly n. -/
theorem shell_listing (m : ℤ → ℕ) (pref : ℕ → ℕ → ℤ)
    (bits : ∀ j n, pref j n = 0 ∨ pref j n = 1)
    (finite : ∀ j, {x : ℤ | m x ≤ j}.Finite) :
    ∃ f : ℕ ≃ ℤ, ∀ (n : ℕ) (x d q : ℤ), q%2 = 1 → d = 2^n*q →
      f.symm x < f.symm (x+d) → m x ≤ m (x+d) ∧
        (m x = m (x+d) → centeredDigit n x = pref (m x) n) := by
  let r := fun x y => m x < m y ∨ m x = m y ∧ byDigit (pref (m x)) x y
  have ord : StrictZOrder r := by
    constructor
    · intro x
      exact fun h => h.elim (lt_irrefl _) (fun g => (byDigit_order _ (bits _)).irrefl x g.2)
    · intro x y z l h
      rcases l with l|⟨e,t⟩ <;> rcases h with h|⟨g,u⟩
      · exact .inl (l.trans h)
      · exact .inl (l.trans_eq g)
      · exact .inl (e.trans_lt h)
      · rw [← e] at u
        exact .inr ⟨e.trans g,(byDigit_order _ (bits _)).trans _ _ _ t u⟩
    · intro x y
      rcases lt_trichotomy (m x) (m y) with l|e|l
      · exact .inr (.inl (.inl l))
      · rcases (byDigit_order _ (bits (m x))).trichot x y with h|h|h
        · exact .inl h
        · exact .inr (.inl (.inr ⟨e,h⟩))
        · rw [e] at h
          exact .inr (.inr (.inr ⟨e.symm,h⟩))
      · exact .inr (.inr (.inl l))
  obtain ⟨f,iso⟩ := ord.listing (fun x => (finite (m x)).subset
    (fun _ h => h.elim le_of_lt (fun e => e.1.le)))
  refine ⟨f,?_⟩
  intro n x d q odd hd h
  rcases (iso _ _).mp h with l|⟨e,t⟩
  · exact ⟨l.le,fun he => False.elim (l.ne he)⟩
  refine ⟨e.le,fun _ => digit_index t ⟨q,by rw [add_sub_cancel_left,hd]⟩ ?_⟩
  rw [centeredDigit_flip odd hd]
  omega

end Erdos195
