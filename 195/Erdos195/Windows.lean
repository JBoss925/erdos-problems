module

public import Erdos195.TwoRay
public import Erdos195.UpperBound
import Erdos195.FourBands
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Nat

@[expose] public section
namespace Erdos195

/-- Only coordinates in [-R,R] are tested. Outside, zero always extends a finite assignment. -/
def WindowOK (R : ℕ) {B : ℕ → ℕ} (p : ∀ x : ℤ, Fin (B x.natAbs + 1)) : Prop :=
  (∀ x y : ℤ, x.natAbs ≤ R → y.natAbs ≤ R → (p x).val = (p y).val → x = y) ∧
  ∀ a b c d : ℤ, a.natAbs ≤ R → b.natAbs ≤ R → c.natAbs ≤ R → d.natAbs ≤ R →
    c = 2*b-a → d = 3*b-2*a →
    (p a).val < (p b).val → (p b).val < (p c).val → (p c).val < (p d).val → False

def FitsWindow (B : ℕ → ℕ) (R : ℕ) : Prop :=
  ∃ p : ∀ x : ℤ, Fin (B x.natAbs + 1), WindowOK R p

private theorem window_closed (B : ℕ → ℕ) (R : ℕ) :
    IsClosed {p : ∀ x : ℤ, Fin (B x.natAbs + 1) | WindowOK R p} := by
  let F := fun x : ℤ => Fin (B x.natAbs + 1)
  let X := ∀ x, F x
  have ev (x : ℤ) : Continuous (fun p : X => p x) := continuous_apply x
  simp only [WindowOK, Set.ofPred_and]
  apply IsClosed.inter
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    exact (isClosed_discrete {t : F x × F y | x.natAbs ≤ R → y.natAbs ≤ R →
      t.1.val = t.2.val → x = y}).preimage ((ev x).prodMk (ev y))
  · iterate 4
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro
    rename_i a b c d
    exact (isClosed_discrete {t : F a × F b × F c × F d |
      a.natAbs ≤ R → b.natAbs ≤ R → c.natAbs ≤ R → d.natAbs ≤ R →
      c = 2*b-a → d = 3*b-2*a → t.1.val < t.2.1.val →
      t.2.1.val < t.2.2.1.val → t.2.2.1.val < t.2.2.2.val → False}).preimage
        ((ev a).prodMk ((ev b).prodMk ((ev c).prodMk (ev d))))

/-- Witnesses need not agree between windows. The same budget must work throughout. -/
theorem fits_all_iff {B : ℕ → ℕ} (hB : Monotone B) :
    (∀ R, FitsWindow B R) ↔
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 ∧ ∀ r, rankGrowth f r ≤ B r := by
  rw [rankGrowth_le_iff_exists_injective_rank hB]
  constructor
  · intro h
    let S := fun R => {p : ∀ x : ℤ, Fin (B x.natAbs + 1) | WindowOK R p}
    have mono : Antitone S := by
      intro i j ij p hp
      exact ⟨fun x y hx hy => hp.1 x y (hx.trans ij) (hy.trans ij),
        fun a b c d ha hb hc hd => hp.2 a b c d (ha.trans ij) (hb.trans ij)
          (hc.trans ij) (hd.trans ij)⟩
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
      (fun i j => ⟨max i j, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
      h (fun i => (window_closed B i).isCompact) (window_closed B)
    have ok (R : ℕ) : WindowOK R p := Set.mem_iInter.mp hp R
    refine ⟨fun x => (p x).val, ?_, ?_, fun x => Nat.le_of_lt_succ (p x).isLt⟩
    · intro x y
      exact (ok (max x.natAbs y.natAbs)).1 x y (le_max_left _ _) (le_max_right _ _)
    · intro a b
      exact (ok (a.natAbs+b.natAbs+(2*b-a).natAbs+(3*b-2*a).natAbs)).2 a b
        (2*b-a) (3*b-2*a) (by omega) (by omega) (by omega) (by omega) rfl rfl
  · rintro ⟨p,inj,free,bd⟩ R
    refine ⟨fun x => ⟨p x,Nat.lt_succ_of_le (bd x)⟩, fun _ _ _ _ => @inj _ _, ?_⟩
    rintro a b c d _ _ _ _ rfl rfl
    exact free a b

theorem answer_three_iff_windows :
    Erdos195Answer 3 ↔ ∃ B, Monotone B ∧ ∀ R, FitsWindow B R := by
  rw [erdos195Answer_three_iff]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨rankGrowth f, rankGrowth_mono f,
      (fits_all_iff (rankGrowth_mono f)).mpr ⟨f,h,fun _ => le_rfl⟩⟩
  · rintro ⟨B,hB,h⟩
    obtain ⟨f,hf,_⟩ := (fits_all_iff hB).mp h
    exact ⟨f,hf⟩

theorem answer_four_iff_windows :
    Erdos195Answer 4 ↔ ∀ B, Monotone B → ∃ R, ¬ FitsWindow B R := by
  have neg : Erdos195Answer 4 ↔ ¬ Erdos195Answer 3 := by
    rw [erdos195Answer_four_iff, erdos195Answer_three_iff]
    simp
  rw [neg,answer_three_iff_windows]
  simp

/-- Reversing the budget and window quantifiers gives an unconditional theorem. -/
theorem each_window_fits (R : ℕ) : ∃ B, Monotone B ∧ FitsWindow B R := by
  obtain ⟨M,p,hm,bd,inj,free⟩ := band_order (2*R)
  have bound (x : ℤ) (hx : x.natAbs ≤ R) := bd (x+R) (by omega) (by omega)
  let q : ℤ → Fin (M.toNat+1) := fun x =>
    ⟨min (p (x+R)).toNat M.toNat, by omega⟩
  have eq (x : ℤ) (hx : x.natAbs ≤ R) : ((q x).val : ℤ) = p (x+R) := by
    have := bound x hx
    simp only [q]
    omega
  refine ⟨fun _ => M.toNat, monotone_const, q, ?_, ?_⟩
  · intro x y hx hy e
    change (q x).val = (q y).val at e
    have := inj (x+R) (y+R) (by omega) (by omega) (by omega) (by omega)
      (by rw [← eq x hx, ← eq y hy, e])
    omega
  · intro a b c d ha hb hc _ h _ ab bc _
    apply free (a+R) (b+R) (c+R) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    · rw [← eq a ha, ← eq b hb]
      exact Int.ofNat_lt.mpr ab
    · rw [← eq b hb, ← eq c hc]
      exact Int.ofNat_lt.mpr bc

end Erdos195
