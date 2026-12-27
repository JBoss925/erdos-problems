module

public import Erdos195.OddInsertion

@[expose] public section
namespace Erdos195

namespace Feedback

/- The queue starts with zero. At stage n read its nth entry, double
it to get c, enqueue a symmetric batch of odd points about c, then c.
Repeated entries are harmless. Only first appearances count. -/

private def center (p : List ℤ) (n : ℕ) := 2*(p[n]?).getD 0

private noncomputable def radius (p : List ℤ) (n : ℕ) : ℤ :=
  |center p n| + n + (p.toFinset.sup Int.natAbs : ℕ)

private noncomputable def batch (p : List ℤ) (n : ℕ) :=
  ((Finset.Icc (center p n - radius p n) (center p n + radius p n)).toList.filter
    (fun x => decide (x%2 = 1)))

private noncomputable def queue : ℕ → List ℤ
  | 0 => [0]
  | n+1 => queue n ++ batch (queue n) n ++ [center (queue n) n]

private noncomputable def front (n : ℕ) := queue n ++ batch (queue n) n

private theorem size (n : ℕ) : n < (queue n).length := by
  induction n with
  | zero => decide
  | succ n ih => rw [queue]; simp only [List.length_append,List.length_cons,List.length_nil]; omega

private theorem extend {n m : ℕ} (le : n ≤ m) : queue n <+: queue m := by
  induction m, le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [queue]
    exact (ih.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)

private noncomputable def v (n : ℕ) := (queue n)[n]'(size n)

private theorem entry (n : ℕ) : center (queue n) n = 2*v n := by
  simp [center,List.getElem?_eq_getElem (size n),v]

private theorem cut (n : ℕ) : queue (n+1) = front n ++ [2*v n] := by
  rw [queue,entry]
  rfl

private theorem read_at {i n : ℕ} (h : i < (queue n).length) :
    v i = (queue n)[i] := by
  unfold v
  rcases le_total i n with l|l
  · exact (extend l).getElem (size i)
  · exact ((extend l).getElem h).symm

private theorem in_batch (x : ℤ) (n : ℕ) :
    x ∈ batch (queue n) n ↔
      |x-2*v n| ≤ radius (queue n) n ∧ x%2 = 1 := by
  simp only [batch,List.mem_filter,Finset.mem_toList,Finset.mem_Icc,entry,decide_eq_true_eq]
  have := le_abs_self (x-2*v n)
  have := neg_le_abs (x-2*v n)
  rcases le_total 0 (x-2*v n) with e|e
  · rw [abs_of_nonneg e]; omega
  · rw [abs_of_nonpos e]; omega

private theorem contains (x : ℤ) (n : ℕ)
    (h : x.natAbs ≤ n ∨ x ∈ queue n) : |x-2*v n| ≤ radius (queue n) n := by
  have bound : x.natAbs ≤ n+(queue n).toFinset.sup Int.natAbs := by
    rcases h with h|h
    · omega
    · exact (Finset.le_sup (f := Int.natAbs) (List.mem_toFinset.mpr h)).trans (Nat.le_add_left _ _)
  have t := abs_add_le x (-(2*v n))
  rw [abs_neg,← sub_eq_add_neg] at t
  unfold radius
  rw [entry]
  have := Int.natCast_natAbs x
  omega

private theorem in_front {x : ℤ} (odd : x%2 = 1) (n : ℕ) :
    x ∈ front n ↔ |x-2*v n| ≤ radius (queue n) n := by
  rw [front,List.mem_append,in_batch]
  exact ⟨fun h => h.elim (fun e => contains _ _ (.inr e)) And.left,fun h => .inr ⟨h,odd⟩⟩

private theorem onto (x : ℤ) : ∃ n, v n = x := by
  suffices ∃ n, x ∈ queue n by
    obtain ⟨n,h⟩ := this
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    exact ⟨i,(read_at hi).trans e⟩
  induction x using WellFounded.induction (measure (fun z : ℤ => z.natAbs)).wf with
  | h x ih =>
    by_cases z : x = 0
    · exact ⟨0,by simp [queue,z]⟩
    by_cases odd : x%2 = 1
    · exact ⟨x.natAbs+1,by
        rw [cut,List.mem_append]
        exact .inl ((in_front odd _).mpr (contains _ _ (.inl le_rfl)))⟩
    obtain ⟨n,h⟩ := ih (x/2) (show (x/2).natAbs < x.natAbs by omega)
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    have := (read_at hi).trans e
    exact ⟨i+1,by rw [cut,List.mem_append]; exact .inr (List.mem_singleton.mpr (by omega))⟩

private noncomputable def p (x : ℤ) := by
  classical
  exact Nat.find (onto x)

private theorem spec (x : ℤ) : v (p x) = x := by
  classical
  exact Nat.find_spec (onto x)

private theorem least {x : ℤ} {i : ℕ} (h : v i = x) : p x ≤ i := by
  classical
  exact Nat.find_min' (onto x) h

private theorem mem_queue (x : ℤ) (n : ℕ) :
    x ∈ queue n ↔ p x < (queue n).length := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    exact lt_of_le_of_lt (least ((read_at hi).trans e)) hi
  · intro h
    exact List.mem_iff_getElem.mpr ⟨p x,h,(read_at h).symm.trans (spec x)⟩

private theorem mem_front (x : ℤ) (n : ℕ) :
    x ∈ front n ↔ p x < (front n).length := by
  have ext : front n <+: queue (n+1) := by rw [cut]; exact List.prefix_append _ _
  have read (i : ℕ) (hi : i < (front n).length) : v i = (front n)[i] :=
    (read_at (hi.trans_le ext.length_le)).trans (ext.getElem hi).symm
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    exact lt_of_le_of_lt (least ((read i hi).trans e)) hi
  · intro h
    exact List.mem_iff_getElem.mpr ⟨p x,h,(read _ h).symm.trans (spec x)⟩

private theorem even_cut {x : ℤ} (nz : x ≠ 0) (n : ℕ) :
    2*x ∈ queue n ↔ p x < n := by
  induction n with
  | zero => simp [queue,nz]
  | succ n ih =>
    rw [cut,List.mem_append,front,List.mem_append,in_batch,ih,List.mem_singleton]
    constructor
    · rintro ((h|h)|e)
      · omega
      · omega
      · have := least (show v n = x by omega)
        omega
    · intro h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|eq
      · exact .inl (.inl lt)
      · exact .inr (by rw [← eq,spec])

private theorem mark {x : ℤ} (nz : x ≠ 0) : p (2*x) = (front (p x)).length := by
  have h := (even_cut nz (p x+1)).mpr (by omega)
  rw [mem_queue,cut,List.length_append,List.length_singleton] at h
  have no : 2*x ∉ front (p x) := by
    rw [front,List.mem_append,even_cut nz,in_batch]
    omega
  rw [mem_front] at no
  omega

private theorem zero_rank : p 0 = 0 := by
  have h := (mem_queue 0 0).mp (by simp [queue])
  simpa [queue] using h

private theorem double_lt (x y : ℤ) (h : p x < p y) : p (2*x) < p (2*y) := by
  have nz : y ≠ 0 := by rintro rfl; rw [zero_rank] at h; omega
  rw [mark nz]
  apply (mem_front _ _).mp
  apply List.mem_append_left
  by_cases z : x = 0
  · rw [mem_queue,z,mul_zero,zero_rank]
    exact lt_of_le_of_lt (Nat.zero_le _) (size _)
  exact (even_cut z _).mpr h

private theorem reflection (b x : ℤ) (odd : x%2 = 1) :
    p x < p (2*b) ↔ p (4*b-x) < p (2*b) := by
  by_cases z : b = 0
  · simp [z,zero_rank]
  rw [mark z,← mem_front,← mem_front,in_front odd,in_front (by omega),spec,
    show 4*b-x-2*b = 2*b-x by omega,abs_sub_comm]

private theorem first_stages :
    queue 2 = [0,0,1,-1,0] ∨ queue 2 = [0,0,-1,1,0] := by
  have b0 : batch (queue 0) 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x
    simp [batch,queue,center,radius]
  have q1 : queue 1 = [0,0] := by rw [queue,b0]; rfl
  have h (x : ℤ) : x ∈ batch (queue 1) 1 ↔ x = 1 ∨ x = -1 := by
    simp [batch,q1,radius,center]
    omega
  have nd : (batch (queue 1) 1).Nodup := List.Nodup.filter _ (Finset.nodup_toList _)
  have pm := (List.perm_ext_iff_of_nodup nd (show ([1,-1] : List ℤ).Nodup by decide)).mpr
    (fun x => by simpa using h x)
  obtain ⟨a,b,ab⟩ := List.length_eq_two.mp pm.length_eq
  have u := h 1
  have w := h (-1)
  rw [ab] at u w
  simp at u w
  rw [queue,ab,q1]
  rcases show (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left; rfl
  · right; rfl

private theorem loss : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    p s < p (5*s) ∧ p (5*s) < p (9*s) ∧ p (9*s) < p (13*s) := by
  obtain ⟨s,hs,q⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ queue 2 = [0,0,s,-s,0] := by
    rcases first_stages with h|h
    · exact ⟨1,.inl rfl,h⟩
    · exact ⟨-1,.inr rfl,by simpa using h⟩
  have v2 : v 2 = s := by
    rw [read_at (n := 2) (by simp [q])]
    simp [q]
  have v3 : v 3 = -s := by
    rw [read_at (n := 2) (by simp [q])]
    simp [q]
  have r2 : radius (queue 2) 2 = 5 := by
    rw [radius,entry,v2,q]
    rcases hs with rfl|rfl <;> decide +kernel
  have max3 : (queue 3).toFinset.sup Int.natAbs = 7 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz
      rw [List.mem_toFinset,cut,front,List.mem_append,List.mem_append,in_batch,r2,v2,q] at hz
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
      have := le_abs_self (z-2*s)
      have := neg_le_abs (z-2*s)
      have bound : -7 ≤ z ∧ z ≤ 7 := by omega
      omega
    · have h : 7*s ∈ (queue 3).toFinset := by
        rw [List.mem_toFinset,cut,List.mem_append]
        left
        rw [front,List.mem_append,in_batch,r2,v2]
        right
        rcases hs with rfl|rfl <;> decide
      have := Finset.le_sup (f := Int.natAbs) h
      omega
  have r3 : radius (queue 3) 3 = 12 := by
    rw [radius,entry,v3,max3]
    rcases hs with rfl|rfl <;> decide
  have sep (i : ℕ) (x y : ℤ) (h : x ∈ front i) (g : y ∉ front i) : p x < p y :=
    lt_of_lt_of_le ((mem_front _ _).mp h) (le_of_not_gt fun e => g ((mem_front _ _).mpr e))
  refine ⟨s,hs,?_,sep 2 _ _ ?_ ?_,sep 3 _ _ ?_ ?_⟩
  · have u : s ∈ queue 2 := by simp [q]
    have w : 5*s ∉ queue 2 := by rw [q]; simp; omega
    rw [mem_queue] at u w
    omega
  all_goals
    rw [in_front (by omega)]
    first | rw [r2,v2] | rw [r3,v3]
    rcases hs with rfl|rfl <;> decide

end Feedback

open Feedback

/-- A single listing, invariant under doubling, blocks every progression
with common difference 2^k times an odd integer and start divisible by 2^k.
Any surviving progression lies in a single valuation class. This queue
actually admits a signed copy of (1,5,9,13) inside the odd class. -/
theorem feedback_listing :
    ∃ f : ℕ ≃ ℤ,
      (∀ x y : ℤ, f.symm (2*x) < f.symm (2*y) ↔ f.symm x < f.symm y) ∧
      (∀ b x : ℤ, x%2 = 1 →
        (f.symm x < f.symm (2*b) ↔ f.symm (4*b-x) < f.symm (2*b))) ∧
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ f.symm s < f.symm (5*s) ∧
        f.symm (5*s) < f.symm (9*s) ∧ f.symm (9*s) < f.symm (13*s)) ∧
      ∀ (k : ℕ) (a d : ℤ), d%2 = 1 →
        ¬ (f.symm (2^k*a) < f.symm (2^k*(a+d)) ∧
           f.symm (2^k*(a+d)) < f.symm (2^k*(a+2*d)) ∧
           f.symm (2^k*(a+2*d)) < f.symm (2^k*(a+3*d))) := by
  have inj : Function.Injective p := by
    intro x y e
    exact (spec x).symm.trans ((congrArg v e).trans (spec y))
  obtain ⟨f,iso⟩ := exists_equiv_order_iso_of_injective p inj
  have dbl (x y : ℤ) : f.symm (2*x) < f.symm (2*y) ↔ f.symm x < f.symm y := by
    rw [iso,iso]
    refine ⟨fun h => ?_,double_lt x y⟩
    rcases lt_trichotomy (p x) (p y) with l|e|g
    · exact l
    · exact False.elim (h.ne (congrArg (fun z => p (2*z)) (inj e)))
    · exact False.elim (h.asymm (double_lt _ _ g))
  have symm (b x : ℤ) (h : x%2 = 1) :
      f.symm x < f.symm (2*b) ↔ f.symm (4*b-x) < f.symm (2*b) := by
    rw [iso,iso,reflection b x h]
  refine ⟨f,dbl,symm,?_,?_⟩
  · simpa only [iso] using loss
  have scale (k : ℕ) (x y : ℤ) :
      f.symm (2^k*x) < f.symm (2^k*y) ↔ f.symm x < f.symm y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_assoc,mul_assoc,dbl,ih]
  have block (x d : ℤ) (odd : x%2 = 1) (hd : d%2 = 1)
      (a : f.symm x < f.symm (x+d)) (b : f.symm (x+d) < f.symm (x+2*d)) : False := by
    have h := symm ((x+d)/2) x odd
    rw [show 2*((x+d)/2) = x+d by omega,show 4*((x+d)/2)-x = x+2*d by omega] at h
    exact b.asymm (h.mp a)
  intro k a d hd
  rw [scale,scale,scale]
  rintro ⟨u,w,z⟩
  by_cases odd : a%2 = 1
  · exact block a d odd hd u w
  · apply block (a+d) d (by omega) hd
    · rwa [show a+d+d = a+2*d by omega]
    · rwa [show a+d+d = a+2*d by omega,show a+d+2*d = a+3*d by omega]

end Erdos195
