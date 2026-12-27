module

public import Erdos195.InfinitePred
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finsupp.Basic

@[expose] public section
namespace Erdos195

abbrev FiveSpace := ℕ →₀ ZMod 5

private def weight5 (x : ZMod 5) : ℕ :=
  if x = 2 then 3 else if x = 3 then 2 else x.val

private theorem digit5 :
    (∀ x y : ZMod 5, weight5 x = weight5 y → x = y) ∧
    ∀ a d : ZMod 5, weight5 a < weight5 (a+d) →
      weight5 (a+d) < weight5 (a+d+d) →
      weight5 (a+d+d) < weight5 (a+d+d+d) → False := by decide +kernel

/-- Compare finite vectors at the highest varying coordinate, reading
the residues there in order 0,1,3,2,4. -/
private def fiveBefore (x y : FiveSpace) : Prop :=
  ∃ k : ℕ, weight5 (x k) < weight5 (y k) ∧ ∀ i > k, x i = y i

private theorem five_trans {x y z : FiveSpace} (l : fiveBefore x y)
    (r : fiveBefore y z) : fiveBefore x z := by
  obtain ⟨i,a,b⟩ := l
  obtain ⟨j,c,d⟩ := r
  refine ⟨max i j,?_,fun k hk => (b k (by omega)).trans (d k (by omega))⟩
  rcases lt_trichotomy i j with h|h|h
  · rwa [max_eq_right h.le,b j h]
  · subst i
    simpa using a.trans c
  · rwa [max_eq_left h.le,← d i h]

private theorem five_compare {x y : FiveSpace} (ne : x ≠ y) :
    fiveBefore x y ∨ fiveBefore y x := by
  let S := (x.support ∪ y.support).filter (fun i => x i ≠ y i)
  have mem (i : ℕ) (e : x i ≠ y i) : i ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_,e⟩
    by_contra miss
    simp only [Finset.mem_union,not_or,Finsupp.notMem_support_iff] at miss
    exact e (miss.1.trans miss.2.symm)
  have hn : S.Nonempty := by
    by_contra h
    apply ne
    ext i
    exact Classical.byContradiction fun e => h ⟨i,mem i e⟩
  let k := S.max' hn
  have after (i : ℕ) (lt : k < i) : x i = y i :=
    Classical.byContradiction fun e => lt.not_ge (Finset.le_max' S _ (mem i e))
  have diff := (Finset.mem_filter.mp (S.max'_mem hn)).2
  rcases lt_or_gt_of_ne (fun h => diff (digit5.1 (x k) (y k) h)) with h|h
  · exact .inl ⟨k,h,after⟩
  · exact .inr ⟨k,h,fun i hi => (after i hi).symm⟩

private theorem finite_box (m : ℕ) : {x : FiveSpace | ∀ i ≥ m, x i = 0}.Finite := by
  let proj (x : FiveSpace) (i : Fin m) := x i
  apply Set.Finite.of_injOn (f := proj) (fun _ _ => Set.mem_univ _) _ Set.finite_univ
  intro x hx y hy e
  ext i
  by_cases h : i < m
  · exact congrFun e ⟨i,h⟩
  · exact (hx i (by omega)).trans (hy i (by omega)).symm

private theorem five_finite (y : FiveSpace) : {x | fiveBefore x y}.Finite := by
  apply (finite_box (y.support.sup id + 1)).subset
  rintro x ⟨k,h,after⟩ i hi
  have nz : y k ≠ 0 := by
    intro e
    rw [e] at h
    exact (Nat.not_lt_zero _) (show weight5 (x k) < 0 from h)
  have bd : k ≤ y.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr nz)
  rw [after i (by omega)]
  exact Finsupp.notMem_support_iff.mp fun mem =>
    (show y.support.sup id < i by omega).not_ge (Finset.le_sup (f := id) mem)

/-- In the countable direct sum of copies of the five-element field,
a natural-number ranking avoids every increasing four-term progression. -/
theorem five_space_escape :
    ∃ p : FiveSpace → ℕ, Function.Injective p ∧
      ∀ x d : FiveSpace, p x < p (x+d) → p (x+d) < p (x+d+d) →
        p (x+d+d) < p (x+d+d+d) → False := by
  let p (x : FiveSpace) := {y | fiveBefore y x}.ncard
  have mono {x y : FiveSpace} (h : fiveBefore x y) : p x < p y := by
    apply Set.ncard_lt_ncard _ (five_finite y)
    refine ⟨fun _ g => five_trans g h,fun sub => ?_⟩
    obtain ⟨_,lt,_⟩ := sub h
    exact lt_irrefl _ lt
  have comp {x y : FiveSpace} (h : p x < p y) : fiveBefore x y :=
    (five_compare (fun e => h.ne (congrArg p e))).resolve_right (fun g => h.asymm (mono g))
  refine ⟨p,?_,?_⟩
  · intro x y e
    by_contra ne
    exact (five_compare ne).elim (fun h => (mono h).ne e) (fun h => (mono h).ne e.symm)
  intro x d a b c
  have step (z : FiveSpace) (h : p z < p (z+d)) :
      ∃ k, weight5 (z k) < weight5 (z k+d k) ∧ d k ≠ 0 ∧ ∀ i > k, d i = 0 := by
    obtain ⟨k,lt,after⟩ := comp h
    simp only [Finsupp.add_apply] at lt after
    refine ⟨k,lt,fun e => ?_,fun i hi => ?_⟩
    · simp [e] at lt
    · exact add_left_cancel ((after i hi).symm.trans (add_zero _).symm)
  obtain ⟨i,ai,ni,fi⟩ := step x a
  obtain ⟨j,bj,nj,fj⟩ := step _ b
  obtain ⟨k,ck,nk,fk⟩ := step _ c
  have e : j = i := le_antisymm (le_of_not_gt fun h => nj (fi _ h))
    (le_of_not_gt fun h => ni (fj _ h))
  have g : k = i := le_antisymm (le_of_not_gt fun h => nk (fi _ h))
    (le_of_not_gt fun h => ni (fk _ h))
  subst j k
  simp only [Finsupp.add_apply] at bj ck
  exact digit5.2 _ _ ai bj ck

/-- Every injective encoding of the natural numbers has arbitrarily late
four-point windows where the leading varying coordinate starts with a
repeat. It therefore cannot be a nonconstant affine line over the field. -/
theorem leading_repeat (v : ℕ → FiveSpace) (inj : Function.Injective v) (N : ℕ) :
    ∃ n ≥ N, ∃ k : ℕ, v n k = 0 ∧ v (n+1) k = 0 ∧
      (v (n+2) k ≠ 0 ∨ v (n+3) k ≠ 0) ∧
      ∀ i > k, v n i = 0 ∧ v (n+1) i = 0 ∧ v (n+2) i = 0 ∧ v (n+3) i = 0 := by
  let m := ((v N).support ∪ (v (N+1)).support).sup id + 1
  let small (n : ℕ) := ∀ i ≥ m, v n i = 0
  have first (n : ℕ) (e : n = N ∨ n = N+1) : small n := by
    intro i hi
    apply Finsupp.notMem_support_iff.mp
    intro h
    have mem : i ∈ (v N).support ∪ (v (N+1)).support := by
      rcases e with rfl|rfl
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    exact hi.not_gt (Nat.lt_succ_of_le (Finset.le_sup (f := id) mem))
  obtain ⟨n,hn,a,b,c⟩ : ∃ n ≥ N, small n ∧ small (n+1) ∧ ¬ small (n+2) := by
    by_contra! closed
    have all (j : ℕ) : small (N+j) ∧ small (N+j+1) := by
      induction j with
      | zero => exact ⟨first _ (.inl rfl),first _ (.inr rfl)⟩
      | succ j ih => exact ⟨ih.2,closed (N+j) (Nat.le_add_right N j) ih.1 ih.2⟩
    apply Set.infinite_range_of_injective (f := fun j => v (N+j))
      (fun _ _ eq => Nat.add_left_cancel (inj eq))
    exact (finite_box m).subset (by rintro _ ⟨j,rfl⟩; exact (all j).1)
  unfold small at c
  push Not at c
  obtain ⟨j,hj,ne⟩ := c
  let s := (v (n+2)).support ∪ (v (n+3)).support
  have mem : j ∈ s := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr ne)
  let k := s.max' ⟨j,mem⟩
  have mk : m ≤ k := hj.trans (Finset.le_max' _ _ mem)
  refine ⟨n,hn,k,a k mk,b k mk,?_,?_⟩
  · simpa only [s,Finset.mem_union,Finsupp.mem_support_iff] using
      (show k ∈ s from Finset.max'_mem _ _)
  · intro i hi
    have out : i ∉ s := fun h => hi.not_ge (Finset.le_max' _ _ h)
    simp only [s,Finset.mem_union,not_or,Finsupp.notMem_support_iff] at out
    exact ⟨a i (by omega),b i (by omega),out⟩

end Erdos195
