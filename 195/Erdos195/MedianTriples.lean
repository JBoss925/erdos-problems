module

public import Erdos195.ProjectionBound
public import Erdos195.ReflectedCover
public import Erdos195.ForcedDigraph
public import Erdos195.DenseStride
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos195

/-- Far along any affine ray, two blocks at t and 2t have half-sized
subsets in strict rank order. All possible first terms lie in a fixed
window and precede both blocks, including the fourth extensions. -/
theorem median_triple_blocks (f : ℕ ≃ ℤ) {q : ℤ} (hq : q ≠ 0) (r : ℤ)
    (W N : ℕ) (hw : 0 < W) :
    let p := fun x : ℤ => f.symm (q*x+r)
    ∃ (t : ℤ) (S T : Finset ℕ) (u v : ℕ), (N : ℤ)+4*W < t ∧ N ≤ u ∧
      S ⊆ Finset.range W ∧ T ⊆ Finset.range W ∧ W ≤ 2*S.card ∧ W ≤ 2*T.card ∧
      (∀ x : ℤ, |x| ≤ 2*W → p x ≤ u) ∧
      (∀ i ∈ S, u < p (t+i) ∧ p (t+i) ≤ v) ∧
      (∀ j ∈ T, v < p (2*t+j)) ∧
      (∀ x : ℤ, t ≤ x → u < p x) := by
  classical
  intro p
  let u := max N (rankGrowth f (2*W*q.natAbs+r.natAbs))
  obtain ⟨D,far⟩ := escape_prefix f u
  have inj : Function.Injective p := fun _ _ he =>
    mul_left_cancel₀ hq (add_right_cancel (f.symm.injective he))
  have small (x : ℤ) (hx : |x| ≤ 2*W) : p x ≤ u := by
    apply le_trans _ (le_max_right _ _)
    apply le_rankGrowth_of_mem_Icc
    apply abs_le.mp
    have h := abs_add_le (q*x) r
    rw [abs_mul] at h
    push_cast
    linarith [mul_le_mul_of_nonneg_left hx (abs_nonneg q)]
  let L := D+r.natAbs+N+4*W+1
  have large (x : ℤ) (hx : (L : ℤ) ≤ x) : u < p x := by
    apply far
    have h := abs_sub (q*x+r) r
    rw [add_sub_cancel_right,abs_mul] at h
    have := le_mul_of_one_le_left (abs_nonneg x) (show 1 ≤ |q| from abs_pos.mpr hq)
    unfold L at hx
    rw [← Int.natCast_natAbs r] at h
    have := le_abs_self x
    omega
  choose med lo hi using fun t : ℕ =>
    median_split (Finset.range W) (fun i : ℕ => p ((t : ℤ)+i))
  have ex : ∃ v : ℕ, ∃ t : ℕ, L ≤ t ∧ med t = v := ⟨_,L,le_rfl,rfl⟩
  obtain ⟨t,ht,eq⟩ := Nat.find_spec ex
  have min : med t ≤ med (2*t) := eq.trans_le (Nat.find_min' ex ⟨2*t,by omega,rfl⟩)
  let S := (Finset.range W).filter fun i : ℕ => p ((t : ℤ)+i) ≤ med t
  let T := (Finset.range W).filter fun j : ℕ => med (2*t) ≤ p (↑(2*t : ℕ)+j)
  have hs : W ≤ 2*S.card := by simpa only [Finset.card_range] using lo t
  have ht' : W ≤ 2*T.card := by simpa only [Finset.card_range] using hi (2*t)
  have tw : (N : ℤ)+4*W < t := by unfold L at ht; omega
  have ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,mi,top⟩ := Finset.exists_max_image S (fun i : ℕ => p ((t : ℤ)+i)) ne
  refine ⟨t,S,T,u,p ((t : ℤ)+i),tw,le_max_left _ _,Finset.filter_subset _ _,
    Finset.filter_subset _ _,hs,ht',small,?_,?_,fun x hx => large _ (by omega)⟩
  · exact fun j mj => ⟨large _ (by omega),top _ mj⟩
  intro j mj
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp mi
  have h := (Finset.mem_filter.mp mj).2
  push_cast at h
  have := Finset.mem_range.mp mem
  exact lt_of_le_of_ne (le.trans (min.trans h)) (inj.ne (by omega))

/-- Parallel rows with equally spaced starts. The two middle rows
generate a monotone triple for every pair of their entries, even off
the diagonal. Every fourth extension must precede its third term. -/
def AlignedRows (f : ℕ ≃ ℤ) (q r : ℤ) (k N : ℕ) : Prop :=
  ∃ (a d s : ℤ) (u v : ℕ), 0 < a ∧ 0 < s ∧ (k : ℤ)*s+N < d ∧
    ∀ i j : ℕ, i < k → j < k →
      let p := fun x : ℤ => f.symm (q*x+r)
      let A := a+(2*(i : ℤ)-j)*s
      let B := a+d+i*s
      let C := a+2*d+j*s
      let E := a+3*d+(2*(j : ℤ)-i)*s
      N < p A ∧ p A ≤ u ∧ u < p B ∧ p B ≤ v ∧ v < p C ∧ u < p E ∧ p E < p C

/-- Reduction for general row length to a finite common-stride assertion
for two half-dense sets. -/
theorem aligned_rows_of_dense_stride {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {k W : ℕ} (hk : 1 < k) (hw : 0 < W)
    (dense : ∀ S T : Finset ℕ, S ⊆ Finset.range W → T ⊆ Finset.range W →
      W ≤ 2*S.card → W ≤ 2*T.card → ∃ b c d : ℕ, 0 < d ∧
        ∀ i : ℕ, i < k → b+i*d ∈ S ∧ c+i*d ∈ T)
    {q : ℤ} (hq : q ≠ 0) (r : ℤ) (N : ℕ) : AlignedRows f q r k N := by
  obtain ⟨D,far⟩ := escape_prefix f N
  let h : ℤ := D+|r|+2*W+1
  let R := q*h+r
  obtain ⟨t,S,T,u,v,ht,_,subS,subT,hs,ht',first,second,third,last⟩ :=
    median_triple_blocks f hq R W N hw
  obtain ⟨b,c,s,pos,run⟩ := dense S T subS subT hs ht'
  have mem (i : ℕ) (hi : i < k) :
      (b : ℤ)+i*s < W ∧ (c : ℤ)+i*s < W := by
    exact_mod_cast And.intro (Finset.mem_range.mp (subS (run i hi).1))
      (Finset.mem_range.mp (subT (run i hi).2))
  have h0 := mem 0 (by omega)
  have h1 := mem 1 hk
  have hk' := mem (k-1) (by omega)
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_one,one_mul] at h0 h1
  rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,sub_mul,one_mul] at hk'
  let a := h+2*b-c
  let d := t+c-b
  have ha : 0 < a := by unfold a h; have := abs_nonneg r; omega
  refine ⟨a,d,s,u,v,ha,by omega,by unfold d; omega,?_⟩
  intro i j hi hj
  let B : ℤ := t+(b+i*s : ℕ)
  let C : ℤ := 2*t+(c+j*s : ℕ)
  have bs := second _ (run i hi).1
  have cs := third _ (run j hj).2
  have geo : |2*B-C| ≤ 2*W ∧ t ≤ 2*C-B := by
    have := mem i hi
    have := mem j hj
    have := mul_nonneg (Int.natCast_nonneg i) (Int.natCast_nonneg s)
    have := mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg s)
    unfold B C
    push_cast
    rw [abs_eq_max_neg]
    omega
  have early := first _ geo.1
  have late := last _ geo.2
  have beyond : N < f.symm (q*(2*B-C)+R) := by
    apply far
    rw [show q*(2*B-C)+R = q*(h+(2*B-C))+r by unfold R; ring]
    have tri := abs_sub (q*(h+(2*B-C))+r) r
    rw [add_sub_cancel_right,abs_mul] at tri
    have := le_mul_of_one_le_left (abs_nonneg (h+(2*B-C))) (show 1 ≤ |q| from abs_pos.mpr hq)
    have := le_abs_self (h+(2*B-C))
    have := (abs_le.mp geo.1).1
    unfold h at *
    omega
  have rev : f.symm (q*(2*C-B)+R) < f.symm (q*C+R) :=
    by
      have hrev := closed_three_ap_law hno (early.trans_lt bs.1) (bs.2.trans_lt cs)
        (by change q*C+R = 2*(q*B+R)-(q*(2*B-C)+R); ring)
      rwa [show q*(2*C-B)+R = 2*(q*C+R)-(q*B+R) by ring]
  dsimp only
  have eqA : q*(a+(2*(i : ℤ)-j)*s)+r = q*(2*B-C)+R := by unfold a B C R; push_cast; ring
  have eqB : q*(a+d+i*s)+r = q*B+R := by unfold a d B R; push_cast; ring
  have eqC : q*(a+2*d+j*s)+r = q*C+R := by unfold a d C R; push_cast; ring
  have eqE : q*(a+3*d+(2*(j : ℤ)-i)*s)+r = q*(2*C-B)+R := by unfold a d B C R; push_cast; ring
  rw [eqA,eqB,eqC,eqE]
  exact ⟨beyond,early,bs.1,bs.2,cs,late,rev⟩

/-- On every affine ray, after every prefix, three aligned rows of
length three force a fourth row with the same stride and reversed
final comparison in every column. -/
theorem aligned_three_rows {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    {q : ℤ} (hq : q ≠ 0) (r : ℤ) (N : ℕ) : AlignedRows f q r 3 N := by
  obtain ⟨_,hw,dense⟩ := dense_stride
  exact aligned_rows_of_dense_stride hno (by decide) hw dense hq r N

end Erdos195
