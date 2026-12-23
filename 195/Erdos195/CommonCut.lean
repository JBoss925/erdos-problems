module

public import Erdos195.Obstructions
public import Erdos195.ForcedDigraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- A length-k progression in the finite index window [0,W). -/
def IndexRun (k W : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a+k*d < W ∧ ∀ i : ℕ, i < k → P (a+i*d)

/-- A cut through any sufficiently long list of distinct ranks has
a progression on each side. Choose the first cut completing one run.
Coloring the pivot separately prevents it from spoiling the second run. -/
theorem split_index_runs (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : ℕ, ∀ p : ℕ → ℕ, Function.Injective p →
      ∃ j : ℕ, j < W ∧ IndexRun k W (fun i => p i ≤ p j) ∧
        IndexRun k W (fun i => p j < p i) := by
  classical
  obtain ⟨W,hW⟩ := van_der_waerden k (by omega) 3 (by decide)
  refine ⟨W, ?_⟩
  intro p hp
  let P (t : ℕ) := IndexRun k W (fun i => p i ≤ t)
  have hex : ∃ t, P t := by
    obtain ⟨a,d,hd,hw,_⟩ := hW (fun _ => 0)
    refine ⟨(Finset.range W).sup p,a,d,hd,hw,?_⟩
    intro i hi
    exact Finset.le_sup (f := p) (Finset.mem_range.mpr (by nlinarith))
  let t := Nat.find hex
  have first : P t := Nat.find_spec hex
  have before : ¬ IndexRun k W (fun i => p i < t) := by
    rintro ⟨a,d,hd,hw,h⟩
    have h0 := h 0 (by omega)
    apply Nat.find_min hex (show t-1 < t by omega)
    exact ⟨a,d,hd,hw,fun i hi => Nat.le_sub_one_of_lt (h i hi)⟩
  obtain ⟨j,hj,he⟩ : ∃ j, j < W ∧ p j = t := by
    by_contra! hn
    apply before
    obtain ⟨a,d,hd,hw,h⟩ := first
    exact ⟨a,d,hd,hw,fun i hi => lt_of_le_of_ne (h i hi) (hn _ (by nlinarith))⟩
  refine ⟨j,hj,by rw [he]; exact first,?_⟩
  rw [he]
  let c (i : ℕ) : Fin 3 := if p i < t then 0 else if p i = t then 1 else 2
  obtain ⟨a,d,hd,hw,h⟩ := hW c
  have same (i : ℕ) (hi : i < k) := congrArg Fin.val (h i hi)
  by_cases ha : p a < t
  · exfalso
    apply before
    refine ⟨a,d,hd,hw,?_⟩
    intro i hi
    have h' := same i hi
    simp only [c,ha,ite_true] at h'
    split at h' <;> first | assumption | split at h' <;> contradiction
  by_cases heq : p a = t
  · have h' := same 1 (by omega)
    simp [c,heq] at h'
    have h1 : p (a+d) = t := by
      split at h' <;> first | contradiction | split at h' <;> first | assumption | contradiction
    have := hp (h1.trans heq.symm)
    omega
  refine ⟨a,d,hd,hw,?_⟩
  intro i hi
  have h' := same i hi
  simp [c,ha,heq] at h'
  split at h' <;> first | contradiction | split at h' <;> first | contradiction | omega

/-- In every coset and at every sufficiently large scale t, a single cut
separates two entire k-term progressions. Either the band at 2t precedes
a run at t, or a run at 3t precedes one at 2t. The same W works for
all listings, cosets and prefix lengths. -/
theorem common_cut_bands (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : ℕ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ q r : ℤ, q ≠ 0 → ∀ N : ℕ, ∃ T : ℤ, ∀ t : ℤ, T < t →
      let p := fun z : ℤ => f.symm (q*z+r)
      ∃ j : ℕ, j < W ∧
        let cut := p (2*t+j)
        N < cut ∧
        ((IndexRun k W (fun i => N < p (2*t+i) ∧ p (2*t+i) ≤ cut) ∧
          IndexRun k W (fun i => cut < p (t+i))) ∨
         (IndexRun k W (fun i => N < p (3*t+2*j-i) ∧ p (3*t+2*j-i) < cut) ∧
          IndexRun k W (fun i => cut < p (2*t+i)))) := by
  classical
  obtain ⟨U,hU⟩ := split_index_runs k hk
  obtain ⟨V,hV⟩ := van_der_waerden k (by omega) 2 (by decide)
  let W := max U V
  refine ⟨W, ?_⟩
  intro f hno q r hq N
  let p (z : ℤ) := f.symm (q*z+r)
  have pinj : Function.Injective p := fun _ _ he =>
    mul_left_cancel₀ hq (add_right_cancel (f.symm.injective he))
  let H := max N ((Finset.Icc (-(W : ℤ)) (2*W : ℤ)).sup p)
  let M := (Finset.range (H+1)).sup (fun i => (f i-r).natAbs)
  have late (z : ℤ) (hz : (M : ℤ) < z) : H < p z := by
    by_contra! h
    have hmax : (f (p z)-r).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i-r).natAbs) (Finset.mem_range.mpr (by omega))
    unfold p at hmax
    rw [f.apply_symm_apply,add_sub_cancel_right,Int.natAbs_mul] at hmax
    have h1 : 1 ≤ q.natAbs := Int.natAbs_pos.mpr hq
    have := Nat.le_mul_of_pos_left z.natAbs h1
    omega
  refine ⟨(M : ℤ)+3*W, ?_⟩
  intro t ht
  have hN : N ≤ H := le_max_left _ _
  have hu : U ≤ W := le_max_left _ _
  have hv : V ≤ W := le_max_right _ _
  obtain ⟨j,hj,early,later⟩ := hU (fun i => p (2*t+i))
    (fun a b he => by have := pinj he; omega)
  let cut := p (2*t+j)
  have hcut : H < cut := late _ (by omega)
  refine ⟨j,by omega,hN.trans_lt hcut,?_⟩
  let color (i : ℕ) : Fin 2 := if cut < p (t+i) then 0 else 1
  obtain ⟨a,d,hd,hw,hcolor⟩ := hV color
  by_cases ha : cut < p (t+a)
  · left
    obtain ⟨b,e,he,hb,first⟩ := early
    refine ⟨⟨b,e,he,by omega,?_⟩,⟨a,d,hd,by omega,?_⟩⟩
    · intro i hi
      have hi' : b+i*e < U := by nlinarith
      exact ⟨hN.trans_lt (late _ (by omega)),first i hi⟩
    · intro i hi
      have h := hcolor i hi
      simp only [color,ha,ite_true] at h
      split at h <;> first | assumption | contradiction
  · right
    obtain ⟨b,e,he,hb,last⟩ := later
    refine ⟨⟨a,d,hd,by omega,?_⟩,⟨b,e,he,by omega,last⟩⟩
    intro i hi
    let u := a+i*d
    have hu' : u < V := by unfold u; nlinarith
    have h := hcolor i hi
    have hle : p (t+u) ≤ cut := by
      simp only [color,ha,ite_false] at h
      split at h <;> first | contradiction | exact le_of_not_gt (by assumption)
    have hlt : p (t+u) < p (2*t+j) := lt_of_le_of_ne hle
      (pinj.ne (by omega))
    have anchor : p (2*u-j) ≤ H := le_trans
      (Finset.le_sup (f := p) (Finset.mem_Icc.mpr (by omega))) (le_max_right _ _)
    have first := anchor.trans_lt (late (t+u) (by omega))
    have forced := closed_three_ap_law hno first hlt (by ring)
    rw [show 2*(q*(2*t+j)+r)-(q*(t+u)+r) = q*(3*t+2*j-u)+r by ring] at forced
    exact ⟨hN.trans_lt (late _ (by omega)),forced⟩

end Erdos195
