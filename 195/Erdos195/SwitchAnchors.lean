module

public import Erdos195.TwoAnchors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- At arbitrarily late successful steps each proposed triple is absent. -/
def SwitchAnchor (f : ℕ ≃ ℤ) (a : ℤ) : Prop :=
  ∀ N : ℕ, ∀ i j k : ℤ, 1 ≤ i → i < j → j < k → k ≤ 9 →
    ∃ d : ℤ, (N : ℤ) < d ∧
      let p := fun l : ℤ => f.symm (a+l*d)
      RayDrop p 9 ∧ (p i < p j ∨ p j < p k)

/-- Restrict the inward test to the same residue class as the outward
records. Both groups of comparisons now use the very same anchor. -/
theorem switch_residue {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ r : Fin 50400, ∀ a : ℤ, a%50400 = r.val → SwitchAnchor f a := by
  obtain ⟨r,out⟩ := frequent_record_residue f 1680 (by decide)
  obtain ⟨g,_,iso⟩ := exists_equiv_avoiding_of_coset (by decide : 2 ≤ 4) hno
    (by decide : (1680 : ℤ) ≠ 0) r.val
  obtain ⟨s,inside⟩ := frequent_last g
  refine ⟨⟨1680*s.val+r.val,by omega⟩,?_⟩
  intro a ha N i j k lo ij jk hi
  change a%50400 = ((1680*s.val+r.val : ℕ) : ℤ) at ha
  let b := (a-r.val)/1680
  have ab : a = 1680*b+r.val := by unfold b; omega
  have bs : b%30 = s.val := by unfold b; omega
  obtain ⟨R,far⟩ := escape_prefix f (f.symm a)
  let L := (N : ℤ)+R+|a|+|b|+1
  have nn := abs_nonneg a
  have nb := abs_nonneg b
  have big : (N : ℤ) < L := by unfold L; omega
  have first (d : ℤ) (hd : L < d) :
      ∀ l : ℤ, l ≠ 0 → f.symm (a+0*d) < f.symm (a+l*d) := by
    intro l ne
    rw [zero_mul,add_zero]
    apply far
    have tri := abs_sub (a+l*d) a
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by omega : 0 < d)] at tri
    have := le_mul_of_one_le_left (by omega : 0 ≤ d) (show 1 ≤ |l| from abs_pos.mpr ne)
    unfold L at hd
    omega
  by_contra! fail
  have use (d : ℤ) (hd : L < d) : CommonOnHits (fun l => f.symm (a+l*d)) i j k := by
    intro hit
    have bad := fail d (by omega)
    have inj := (grid_free hno a d (by omega)).1
    exact ⟨lt_of_le_of_ne (le_of_not_gt fun e => bad ⟨hit,.inr e⟩) (inj.ne jk.ne'),
      lt_of_le_of_ne (le_of_not_gt fun e => bad ⟨hit,.inl e⟩) (inj.ne ij.ne')⟩
  obtain ⟨x,hx,ox,mx⟩ := out (1680*L+a)
  let t := (x-a)/1680
  have ex : a+1680*t = x := by unfold t; omega
  have ht : L < t := by omega
  obtain ⟨inj,free⟩ := grid_free hno a t (by omega)
  have recordLift (l : ℤ) (hl : 1680 < l) : f.symm (a+1680*t) < f.symm (a+l*t) := by
    rw [ex]
    have := mul_lt_mul_of_pos_right hl (show 0 < t by omega)
    have : 0 < x := by unfold L at hx; have := neg_le_abs a; omega
    exact ox _ (.inl (by omega))
  have options := four_candidates inj free (first t ht) recordLift lo ij jk hi
    (fun m hm => by
      have pos : 1 ≤ m := by
        simp only [recordSteps,Finset.mem_insert,Finset.mem_singleton] at hm
        omega
      have := le_mul_of_one_le_left (by omega : 0 ≤ t) pos
      simpa only [mul_assoc] using use (m*t) (by omega))
  have idx : j = 5 ∨ j = 6 := by omega
  obtain ⟨y,hy,ly,my⟩ := inside (30*L+b)
  let u := (y-b)/30
  have ey : b+30*u = y := by unfold u; omega
  obtain ⟨v,vb,eq⟩ : ∃ v : ℤ, L < v ∧ b+j*v = y := by
    rcases idx with rfl|rfl
    · exact ⟨6*u,by omega,by omega⟩
    · exact ⟨5*u,by omega,by omega⟩
  let d := 1680*v
  have hd : L < d := by unfold d; omega
  have before (l : ℤ) (hl : 1 ≤ l ∧ l < j) : f.symm (a+l*d) < f.symm (a+j*d) := by
    have pre : g.symm (b+l*v) < g.symm (b+j*v) := by
      rw [eq]
      apply ly
      · have := le_mul_of_one_le_left (by omega : 0 ≤ v) hl.1
        have := neg_le_abs b
        unfold L at vb
        omega
      · have := mul_lt_mul_of_pos_right hl.2 (by omega : 0 < v)
        omega
    have lift (z : ℤ) : 1680*(b+z*v)+r.val = a+z*d := by rw [ab]; unfold d; ring
    have := (iso _ _).mp pre
    rwa [lift,lift] at this
  obtain ⟨ib,fb⟩ := grid_free hno a d (by omega)
  have hit := inner_hit ib fb (first d hd) idx (before 4 (by omega))
  exact (before i ⟨lo,ij⟩).asymm (use d hd hit).2

/-- Even a choice rule that sees the entire listing must change its output
between consecutive successful steps arbitrarily far out. -/
theorem consecutive_switches {f : ℕ ≃ ℤ} {a : ℤ} (sw : SwitchAnchor f a)
    (pick : ℤ → ℤ × ℤ × ℤ)
    (valid : ∀ d : ℤ, 0 < d →
      let p := fun l : ℤ => f.symm (a+l*d)
      RayDrop p 9 →
      let (i,j,k) := pick d
      1 ≤ i ∧ i < j ∧ j < k ∧ k ≤ 9 ∧ p k < p j ∧ p j < p i)
    (N : ℕ) :
    let hit := fun d : ℤ => RayDrop (fun l => f.symm (a+l*d)) 9
    ∃ d e : ℤ, (N : ℤ) < d ∧ d < e ∧ hit d ∧ hit e ∧ pick d ≠ pick e ∧
      ∀ v : ℤ, d < v → v < e → ¬ hit v := by
  classical
  intro hit
  obtain ⟨b,hb,hb',_⟩ := sw N 1 2 3 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨i,j,k,hp⟩ : ∃ i j k, pick b = (i,j,k) := ⟨_,_,_,rfl⟩
  have good := valid b (by omega) hb'
  rw [hp] at good
  obtain ⟨lo,ij,jk,hi,_,_⟩ := good
  obtain ⟨w,hw,hitw,diff⟩ := sw b.toNat i j k lo ij jk hi
  have ne : pick b ≠ pick w := by
    intro eq
    have ok := valid w (by omega) hitw
    rw [← eq,hp] at ok
    dsimp only at ok diff
    rcases diff with l|l
    · exact l.asymm ok.2.2.2.2.2
    · exact l.asymm ok.2.2.2.2.1
  let S := (Finset.Icc b w).filter hit
  have bw : b < w := by omega
  have wb : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hitw⟩
  have bb : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hb'⟩
  let T := S.filter fun x => pick b ≠ pick x
  have nt : T.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨wb,ne⟩⟩
  let e := T.min' nt
  obtain ⟨es,en⟩ := Finset.mem_filter.mp (show e ∈ T from Finset.min'_mem T nt)
  have be : b < e := lt_of_le_of_ne (Finset.mem_Icc.mp (Finset.mem_filter.mp es).1).1
    (fun eq => en (congrArg pick eq))
  let U := S.filter fun x => x < e
  have nu : U.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨bb,be⟩⟩
  let d := U.max' nu
  obtain ⟨ds,de⟩ := Finset.mem_filter.mp (show d ∈ U from Finset.max'_mem U nu)
  have bd := (Finset.mem_Icc.mp (Finset.mem_filter.mp ds).1).1
  refine ⟨d,e,by omega,de,(Finset.mem_filter.mp ds).2,(Finset.mem_filter.mp es).2,?_,?_⟩
  · intro eq
    have mem : d ∈ T := Finset.mem_filter.mpr ⟨ds,fun h => en (h.trans eq)⟩
    exact de.not_ge (Finset.min'_le T d mem)
  · intro v dv ve hv
    have ew := (Finset.mem_Icc.mp (Finset.mem_filter.mp es).1).2
    have vs : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hv⟩
    exact dv.not_ge (Finset.le_max' U v (Finset.mem_filter.mpr ⟨vs,ve⟩))

end Erdos195
