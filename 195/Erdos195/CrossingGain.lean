module

public import Erdos195.Obstructions
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Erdos195

/-- An ordered sequence of r+1 visits which alternates across [a,b]. -/
def Crossings (p : ℕ → ℕ) (T a b r : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, (∀ i, i ≤ r → p (x i) < T) ∧
    (∀ i, i < r → p (x i) < p (x (i+1))) ∧
    ∀ i, i < r → (x i ≤ a ∧ b ≤ x (i+1)) ∨ (b ≤ x i ∧ x (i+1) ≤ a)

/-- Neither orientation of a four-term progression is monotone in rank. -/
def AvoidsFour (p : ℕ → ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ((∀ i : ℕ, i+1 < 4 → p (a+i*d) < p (a+(i+1)*d)) ∨
    (∀ i : ℕ, i+1 < 4 → p (a+(i+1)*d) < p (a+i*d)))

/-- Within each color, the ranks avoid both orientations of every
monochromatic four-term progression. -/
def AvoidsMonoFourOn {C : ℕ} (p : ℕ → ℕ) (c : ℕ → Fin C) (B : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a+3*d ≤ B → (∀ i : ℕ, i < 4 → c (a+i*d) = c a) →
    ¬ ((∀ i : ℕ, i+1 < 4 → p (a+i*d) < p (a+(i+1)*d)) ∨
       (∀ i : ℕ, i+1 < 4 → p (a+(i+1)*d) < p (a+i*d)))

private def spans (a b u v : ℕ) : Prop :=
  (u ≤ a ∧ b ≤ v) ∨ (b ≤ u ∧ v ≤ a)

/-- Insert two visits in the slot immediately before index k.
Only r+2 visits are retained, so the last slot also works. -/
private theorem insert_visits {p : ℕ → ℕ} {T a b r k u v : ℕ} {x : ℕ → ℕ}
    (time : ∀ i, i ≤ r → p (x i) < T)
    (inc : ∀ i, i < r → p (x i) < p (x (i+1)))
    (alt : ∀ i, i < r → spans a b (x i) (x (i+1)))
    (hk : k ≤ r+1) (uv : p u < p v) (vt : p v < T) (su : spans a b u v)
    (pre : 0 < k → p (x (k-1)) < p u ∧ spans a b (x (k-1)) u)
    (post : k ≤ r → p v < p (x k) ∧ spans a b v (x k)) :
    Crossings p T a b (r+1) := by
  let y (i : ℕ) := if i < k then x i else if i = k then u else if i = k+1 then v else x (i-2)
  have pairs (i : ℕ) (hi : i < r+1) :
      p (y i) < p (y (i+1)) ∧ spans a b (y i) (y (i+1)) := by
    by_cases h : i+1 < k
    · simp only [y,h,(by omega : i < k),↓reduceIte]
      exact ⟨inc i (by omega),alt i (by omega)⟩
    by_cases e : i+1 = k
    · subst k
      simpa [y] using pre (Nat.succ_pos i)
    by_cases e : i = k
    · subst i
      simpa [y] using And.intro uv su
    by_cases e : i = k+1
    · subst i
      simpa [y,show ¬ k+1+1 < k by omega,show k+1+1 ≠ k by omega] using post (by omega)
    have eq : i+1-2 = i-2+1 := by omega
    have tail (j : ℕ) (g : k+1 < j) : y j = x (j-2) := by
      unfold y
      split_ifs <;> first | rfl | omega
    rw [tail i (by omega), tail (i+1) (by omega),eq]
    exact ⟨inc _ (by omega),alt _ (by omega)⟩
  refine ⟨y,?_,fun i hi => (pairs i hi).1,fun i hi => (pairs i hi).2⟩
  intro i hi
  unfold y
  split_ifs
  · exact time _ (by omega)
  · exact uv.trans vt
  · exact vt
  · exact time _ (by omega)

private theorem rank_slot (x p : ℕ → ℕ) (r n : ℕ) :
    ∃ k ≤ r+1, (0 < k → p (x (k-1)) ≤ p n) ∧ (k ≤ r → p n < p (x k)) := by
  have ex : ∃ k, r < k ∨ p n < p (x k) := ⟨r+1,.inl (by omega)⟩
  refine ⟨Nat.find ex,Nat.find_min' ex (.inl (by omega : r < r+1)),?_,?_⟩
  · intro h
    have e := Nat.find_min ex (show Nat.find ex-1 < Nat.find ex by omega)
    omega
  · have := Nat.find_spec ex
    omega

/-- In a single time slot, an arithmetic grid of four points has
a consecutive pair occurring in either prescribed direction. -/
private theorem orient_pair {p : ℕ → ℕ} (inj : Function.Injective p)
    {C B : ℕ} {c : ℕ → Fin C} (avoid : AvoidsMonoFourOn p c B) (a d : ℕ) (hd : 0 < d)
    (inside : a+3*d ≤ B)
    (same : ∀ i : ℕ, i < 4 → c (a+i*d) = c a) (up : Prop) :
    ∃ j : ℕ, j+1 < 4 ∧ (up → p (a+j*d) < p (a+(j+1)*d)) ∧
      (¬up → p (a+(j+1)*d) < p (a+j*d)) := by
  classical
  have ne (j : ℕ) : p (a+j*d) ≠ p (a+(j+1)*d) :=
    inj.ne (by rw [Nat.succ_mul]; omega)
  by_contra h
  have h (j : ℕ) (hj : j+1 < 4) (u : up → p (a+j*d) < p (a+(j+1)*d))
      (v : ¬up → p (a+(j+1)*d) < p (a+j*d)) := h ⟨j,hj,u,v⟩
  apply avoid a d hd inside same
  by_cases g : up
  · right
    intro j hj
    exact lt_of_le_of_ne (le_of_not_gt fun hh => h j hj (fun _ => hh) (fun hg => (hg g).elim))
      (ne j).symm
  · left
    intro j hj
    exact lt_of_le_of_ne (le_of_not_gt fun hh => h j hj (fun hg => (g hg).elim) (fun _ => hh))
      (ne j)

private theorem grid_pair (R W : ℕ) {C B : ℕ}
    (hw : ∀ c : ℕ → Fin (Fintype.card (Fin (R+2) × Fin C)), HasMonoAP c 4 W)
    {p : ℕ → ℕ} {c : ℕ → Fin C} (inj : Function.Injective p) (avoid : AvoidsMonoFourOn p c B)
    {r : ℕ} (hr : r < R) (x : ℕ → ℕ) (a w : ℕ) (pos : 0 < w)
    (lim : a+(W+2)*w ≤ B) (dir : ℕ → Prop) :
    ∃ i k u v : ℕ, i < W+2 ∧ k ≤ r+1 ∧ p u < p v ∧
      a < u ∧ u < a+(W+2)*w ∧ a < v ∧ v < a+(W+2)*w ∧
      (0 < k → p (x (k-1)) ≤ p u) ∧ (k ≤ r → p v < p (x k)) ∧
      (dir k → u ≤ a+i*w ∧ a+(i+1)*w ≤ v) ∧
      (¬dir k → v ≤ a+i*w ∧ a+(i+1)*w ≤ u) := by
  classical
  choose slot bd left right using rank_slot x p r
  let grid (j : ℕ) := a+(j+1)*w
  let color (j : ℕ) : Fin (R+2) := ⟨slot (grid j),by have := bd (grid j); omega⟩
  let enc := Fintype.equivFin (Fin (R+2) × Fin C)
  obtain ⟨s,d,hd,bound,eq⟩ := hw (fun j => enc (color j,c (grid j)))
  have same (j : ℕ) (hj : j < 4) : (color (s+j*d),c (grid (s+j*d))) = (color s,c (grid s)) :=
    enc.injective (eq j hj)
  let k := slot (grid s)
  have same' (j : ℕ) (hj : j < 4) : slot (grid (s+j*d)) = k :=
    congrArg (fun e => e.1.val) (same j hj)
  have expand (j : ℕ) : grid (s+j*d) = grid s+j*(d*w) := by unfold grid; ring
  have inside3 : grid s+3*(d*w) ≤ B := by
    rw [← expand]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right w
      (by omega : s+3*d+1 ≤ W+2)) a) lim
  obtain ⟨j,hj,up,down⟩ := orient_pair inj avoid (grid s) (d*w) (Nat.mul_pos hd pos) inside3
    (by intro i hi; rw [← expand]; exact congrArg Prod.snd (same i hi)) (dir k)
  rw [← expand j,← expand (j+1)] at up down
  have big : s+(j+1)*d < W := lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j+1 ≤ 4)) _) bound
  have gap : s+j*d+1 ≤ s+(j+1)*d := by rw [Nat.succ_mul]; omega
  have inside (n : ℕ) (hn : n < W) : a < grid n ∧ grid n < a+(W+2)*w := by
    unfold grid
    exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) pos),
      Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by omega) pos) _⟩
  have cross : a+(s+j*d+1+1)*w ≤ grid (s+(j+1)*d) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right w (by omega : s+j*d+1+1 ≤ s+(j+1)*d+1)) _
  have before (n : ℕ) (e : slot (grid n) = k) (h : 0 < k) :
      p (x (k-1)) ≤ p (grid n) := by rw [← e] at h ⊢; exact left _ h
  have after (n : ℕ) (e : slot (grid n) = k) (h : k ≤ r) :
      p (grid n) < p (x k) := by rw [← e] at h ⊢; exact right _ h
  obtain ⟨ls,hs⟩ := inside (s+j*d) (by omega)
  obtain ⟨lt,ht⟩ := inside _ big
  by_cases yes : dir k
  · exact ⟨s+j*d+1,k,_,_,by omega,bd _,up yes,ls,hs,lt,ht,before _ (same' j (by omega)),
      after _ (same' _ hj),fun _ => ⟨le_rfl,cross⟩,fun hn => (hn yes).elim⟩
  · exact ⟨s+j*d+1,k,_,_,by omega,bd _,down yes,lt,ht,ls,hs,before _ (same' _ hj),
      after _ (same' j (by omega)),fun h => (yes h).elim,fun _ => ⟨le_rfl,cross⟩⟩

/-- Split into a uniform number of equal children. A monochromatic
progression of interior grid points in one time slot supplies two
additional visits across a child, hence at least one extra crossing. -/
theorem colored_crossing_gain (C R : ℕ) (hC : 0 < C) :
    ∃ m : ℕ, 1 < m ∧ ∀ {p : ℕ → ℕ} {c : ℕ → Fin C} {B : ℕ},
    Function.Injective p → AvoidsMonoFourOn p c B →
    ∀ {T a w r : ℕ}, r < R → 0 < w → a+m*w ≤ B → (∀ x, a ≤ x → x ≤ a+m*w → p x < T) →
    Crossings p T a (a+m*w) r → ∃ i < m, Crossings p T (a+i*w) (a+(i+1)*w) (r+1) := by
  have posC : Nonempty (Fin C) := ⟨⟨0,hC⟩⟩
  obtain ⟨W,hw⟩ := van_der_waerden 4 (by omega)
    (Fintype.card (Fin (R+2) × Fin C)) Fintype.card_pos
  refine ⟨W+2,by omega,?_⟩
  intro p c B inj avoid T a w r hr pos lim all h
  obtain ⟨x,time,inc,alt⟩ := h
  let b := a+(W+2)*w
  have ab : a < b := Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) pos)
  by_cases zero : r = 0
  · subst r
    refine ⟨0,by omega,?_⟩
    simp only [Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul]
    have hi : a+w ≤ b := by unfold b; rw [Nat.add_mul]; omega
    have ta := all a le_rfl ab.le
    have tb := all b ab.le le_rfl
    rcases lt_or_gt_of_ne (inj.ne ab.ne) with e|e
    · refine ⟨fun j => if j = 0 then a else b,fun j _ => ?_,?_,?_⟩
      · dsimp only; split <;> assumption
      · intro j hj; simp [show j = 0 by omega,e]
      · intro j hj; simp [show j = 0 by omega,hi]
    · refine ⟨fun j => if j = 0 then b else a,fun j _ => ?_,?_,?_⟩
      · dsimp only; split <;> assumption
      · intro j hj; simp [show j = 0 by omega,e]
      · intro j hj; simp [show j = 0 by omega,hi]
  let dir (k : ℕ) := if k = 0 then x 0 ≤ a else b ≤ x (k-1)
  obtain ⟨i,k,u,v,hi,hk,uv,lu,hu,lv,hv,pre,post,up,down⟩ :=
    grid_pair R W hw inj avoid hr x a w pos lim dir
  have lo : a ≤ a+i*w := by omega
  have top : a+(i+1)*w ≤ b :=
    Nat.add_le_add_left (Nat.mul_le_mul_right w hi) _
  have strict : a+i*w < a+(i+1)*w := by rw [Nat.succ_mul]; omega
  have sides (n : ℕ) (hn : n ≤ r) : x n ≤ a ∨ b ≤ x n := by
    rcases lt_or_eq_of_le hn with e|e
    · have := alt n e
      unfold b; omega
    · have g := alt (n-1) (by omega)
      rw [show n-1+1 = n by omega] at g
      unfold b; omega
  have prev (g : 0 < k) : (dir k → b ≤ x (k-1)) ∧ (¬dir k → x (k-1) ≤ a) := by
    have := sides (k-1) (by omega)
    simp only [dir,show k ≠ 0 by omega,↓reduceIte]
    omega
  have next (g : k ≤ r) : (dir k → x k ≤ a) ∧ (¬dir k → b ≤ x k) := by
    by_cases e : k = 0
    · subst k
      have := sides 0 (by omega)
      simp only [dir,↓reduceIte]
      omega
    · have hh := alt (k-1) (by omega)
      rw [show k-1+1 = k by omega] at hh
      simp only [dir,e,↓reduceIte]
      unfold b at *
      omega
  refine ⟨i,hi,insert_visits (x := x) time inc ?_ hk uv (all _ lv.le hv.le) ?_ ?_ ?_⟩
  · intro j hj
    have := alt j hj
    unfold spans; unfold b at top; omega
  · by_cases h : dir k
    · exact .inl (up h)
    · exact .inr ⟨(down h).2,(down h).1⟩
  · intro g
    have ne : x (k-1) ≠ u := by
      have := sides (k-1) (by omega)
      unfold b at this; omega
    refine ⟨lt_of_le_of_ne (pre g) (inj.ne ne),?_⟩
    by_cases h : dir k
    · exact .inr ⟨top.trans ((prev g).1 h),(up h).1⟩
    · exact .inl ⟨((prev g).2 h).trans lo,(down h).2⟩
  · intro g
    refine ⟨post g,?_⟩
    by_cases h : dir k
    · exact .inr ⟨(up h).2,((next g).1 h).trans lo⟩
    · exact .inl ⟨(down h).1,top.trans ((next g).2 h)⟩

theorem crossing_gain (R : ℕ) :
    ∃ m : ℕ, 1 < m ∧ ∀ {p : ℕ → ℕ}, Function.Injective p → AvoidsFour p →
    ∀ {T a w r : ℕ}, r < R → 0 < w → (∀ x, a ≤ x → x ≤ a+m*w → p x < T) →
    Crossings p T a (a+m*w) r → ∃ i < m, Crossings p T (a+i*w) (a+(i+1)*w) (r+1) := by
  obtain ⟨m,hm,gain⟩ := colored_crossing_gain 1 R Nat.one_pos
  refine ⟨m,hm,?_⟩
  intro p inj avoid T a w r hr pos all h
  exact gain (c := fun _ => 0) (B := a+m*w) inj (fun x d hd _ _ => avoid x d hd) hr pos le_rfl all h

end Erdos195
