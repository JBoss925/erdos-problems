module

public import Erdos195.Fusion
public import Erdos195.ShellAnnulus
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- The shell hypotheses used by the step-set construction, allowing the
boundaries and digit preferences to change with each listing. -/
structure ShellModel (f : ℕ ≃ ℤ) where
  B : ℕ → ℤ
  m : ℤ → ℕ
  pref : ℕ → ℕ → ℤ
  pos : ∀ i, 0 < B i
  grow : ∀ i, 8*B i ≤ B (i+1)
  up : ∀ x, |x| < B (m x+1)
  lo : ∀ x, 0 < m x → B (m x) ≤ |x|
  flip : ∀ i, pref (i+1) 0 = 1-pref i 0
  bits : ∀ i, pref i 0 = 0 ∨ pref i 0 = 1
  order : ∀ (k : ℕ) (x d q : ℤ), q%2 = 1 → d = 2^k*q →
      f.symm x < f.symm (x+d) → m x ≤ m (x+d) ∧
        (m x = m (x+d) → centeredDigit k x = pref (m x) k)

private theorem must_change {f : ℕ ≃ ℤ} (s : ShellModel f) (D : ℕ → ℕ)
    (mono : Monotone D) (R : ℕ) (t e : ℤ) (he : e = 1 ∨ e = -1)
    (p : ∀ x : ℤ, Fin (D x.natAbs+1))
    (iso : ∀ x y : ℤ, x.natAbs ≤ R → y.natAbs ≤ R →
      ((p x).val < (p y).val ↔ f.symm (t+x) < f.symm (t+y)))
    (u : ℕ) (fit : u+2*D (u+1)+1 ≤ R) (j : ℕ)
    (same : ∀ k : ℕ, u ≤ k → k ≤ u+2*D (u+1)+1 → s.m (t+e*k) = j) : False := by
  let v (k : ℕ) := e*k
  have mag (k : ℕ) : (v k).natAbs = k := by unfold v; rcases he with rfl|rfl <;> simp
  have digit (k : ℕ) : centeredDigit 0 (t+v k) = (t+v k)%2 := by
    unfold centeredDigit
    norm_num
    omega
  obtain ⟨b,hb,late⟩ : ∃ b : ℕ, (b = u ∨ b = u+1) ∧ (t+v b)%2 ≠ s.pref j 0 := by
    by_cases eq : (t+v u)%2 = s.pref j 0
    · refine ⟨u+1,.inr rfl,?_⟩
      unfold v at *
      rcases he with rfl|rfl <;> simp only [one_mul,neg_mul] at * <;> omega
    · exact ⟨u,.inl rfl,eq⟩
  let a := 2*u+1-b
  have ha : u ≤ a ∧ a ≤ u+1 := by unfold a; omega
  let x (i : ℕ) := v (a+2*i)
  have inj : Function.Injective x := by
    intro i k h
    have m := congrArg Int.natAbs h
    unfold x at m
    rw [mag,mag] at m
    omega
  have before (i : ℕ) (hi : i ≤ D (u+1)) : (p (x i)).val < (p (v b)).val := by
    have diff : (x i-v b)%2 = 1 := by
      unfold x v a
      rcases he with rfl|rfl <;> simp only [one_mul,neg_mul] <;> omega
    apply (iso _ _ (by unfold x; rw [mag]; omega) (by rw [mag]; omega)).mpr
    by_contra! bad
    have ne : t+v b ≠ t+x i := by omega
    have l := lt_of_le_of_ne bad (f.symm.injective.ne ne)
    have h := s.order 0 (t+v b) (x i-v b) (x i-v b) diff (by simp)
    rw [show t+v b+(x i-v b) = t+x i by omega] at h
    have eq : s.m (t+v b) = j := same b (by omega) (by omega)
    have eq' : s.m (t+x i) = j := same (a+2*i) (by omega) (by omega)
    have w := (h l).2 (eq.trans eq'.symm)
    rw [eq,digit] at w
    exact late w
  have lim : (p (v b)).val ≤ D (u+1) := by
    have h := (p (v b)).isLt
    exact (Nat.le_of_lt_succ h).trans (mono (by rw [mag]; omega))
  have count := Finset.card_le_card_of_injOn
    (s := Finset.range (D (u+1)+1)) (t := Finset.range (D (u+1)))
    (fun i => (p (x i)).val)
    (fun i hi => Finset.mem_range.mpr ((before i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans_le lim))
    (by
      intro i hi k hk eq
      have ii := Finset.mem_range.mp hi
      have kk := Finset.mem_range.mp hk
      have l := iso (x i) (x k) (by unfold x; rw [mag]; omega) (by unfold x; rw [mag]; omega)
      have r := iso (x k) (x i) (by unfold x; rw [mag]; omega) (by unfold x; rw [mag]; omega)
      apply inj
      apply add_left_cancel (a := t)
      apply f.symm.injective
      exact le_antisymm (le_of_not_gt fun h => eq.not_gt (r.mpr h))
        (le_of_not_gt fun h => eq.not_lt (l.mpr h)))
  simp at count

/-- A translated window with compressed deadlines forces a small bad
length. Only two evaluations of the deadline function are needed. -/
theorem shell_budget_obstruction (D : ℕ → ℕ) (mono : Monotone D) :
    ∃ R : ℕ, ∀ f : ℕ ≃ ℤ, ShellModel f → LocalBudget f D R →
      ∃ L ∈ Finset.Icc 1 (2*R/3), BadLength f L := by
  let h := 2*D 1+1
  let k := h+2*D (h+1)+1
  let R := 4*k
  have hk : h ≤ k := by unfold k; omega
  have kr : k ≤ R := by unfold R; omega
  refine ⟨R,?_⟩
  rintro f s ⟨t,p,iso⟩
  obtain ⟨e,he,out⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      ∀ i : ℕ, |t+e*i| = |t|+i := by
    rcases le_total 0 t with a|a
    · refine ⟨1,.inl rfl,fun i => ?_⟩
      rw [one_mul,abs_of_nonneg (by omega : 0 ≤ t+i),abs_of_nonneg a]
    · refine ⟨-1,.inr rfl,fun i => ?_⟩
      rw [neg_one_mul,abs_of_nonpos (by omega : t+ -(i : ℤ) ≤ 0),abs_of_nonpos a]
      omega
  let z (i : ℕ) := t+e*i
  have bm : Monotone s.B := monotone_nat_of_le_succ fun i => by
    have := s.pos i
    have := s.grow i
    omega
  have inc : Monotone (fun i => s.m (z i)) := by
    intro i j ij
    by_contra! lt
    have a := (s.up (z j)).trans_le (bm (show s.m (z j)+1 ≤ s.m (z i) from lt))
    have b := s.lo (z i) (by change s.m (z j) < s.m (z i) at lt; omega)
    unfold z at a b
    rw [out] at a b
    omega
  have jump (u : ℕ) (fit : u+2*D (u+1)+1 ≤ R) :
      s.m (z u) < s.m (z (u+2*D (u+1)+1)) := by
    by_contra! le
    apply must_change s D mono R t e he p iso u fit (s.m (z u))
    intro i a b
    exact le_antisymm ((inc b).trans le) (inc a)
  have a : s.m (z 0) < s.m (z h) := by
    have fit : 0+2*D (0+1)+1 ≤ R := by simpa [h] using hk.trans kr
    simpa [h] using jump 0 fit
  have b : s.m (z h) < s.m (z k) := jump h kr
  have left := (s.up (z 0)).trans_le (bm (show s.m (z 0)+1 ≤ s.m (z h) from a))
  have right := (bm (show s.m (z h)+1 ≤ s.m (z k) from b)).trans (s.lo (z k) (by omega))
  have big : s.B 2 ≤ s.B (s.m (z h)+1) := bm (by omega)
  have g := s.grow (s.m (z h))
  unfold z at left right g big
  rw [out,Nat.cast_zero] at left
  rw [out] at right
  have bound : s.B 2 ≤ 2*k := by omega
  have := s.pos 0
  have : 8*s.B 0 ≤ s.B 1 := s.grow 0
  have : 8*s.B 1 ≤ s.B 2 := s.grow 1
  let d := 2*(s.B 2/2)-1
  have odd : d%2 = 1 := by unfold d; omega
  obtain ⟨x,_,u,v,w⟩ := shell_annulus s.pos s.grow s.up s.lo s.flip s.bits s.order (j := 1)
    (by decide) (by norm_num; omega) odd (show d = 2^0*d by simp)
    (by norm_num; unfold d; omega) (by norm_num; unfold d; omega)
  exact ⟨d.natAbs,Finset.mem_Icc.mpr (by unfold R d; omega),x,d,rfl,u,v,w⟩


/-- The disjoint-length construction cannot meet the fusion criterion
even with independently translated windows and compressed ranks. -/
theorem shell_family_limit (D : ℕ → ℕ) (mono : Monotone D) :
    ∃ R : ℕ, ∀ F : ℕ → (ℕ ≃ ℤ),
      (∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j) →
      ∀ I : Finset ℕ, (∀ i ∈ I, Nonempty (ShellModel (F i)) ∧ LocalBudget (F i) D R) →
        I.card ≤ 2*R/3 := by
  classical
  obtain ⟨R,h⟩ := shell_budget_obstruction D mono
  refine ⟨R,?_⟩
  intro F disj I ok
  choose! L mem bad using fun i hi => h (F i) (Classical.choice (ok i hi).1) (ok i hi).2
  have bound := Finset.card_le_card_of_injOn (s := I) (t := Finset.Icc 1 (2*R/3)) L
    (fun i hi => mem i hi) (fun i hi j hj eq => disj _ i j (bad i hi) (eq.symm ▸ bad j hj))
  simpa using bound

end Erdos195
