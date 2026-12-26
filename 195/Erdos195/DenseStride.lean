module

public import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- Two sets of density at least one half contain triples of the same
positive stride. Project a dense difference fiber to the first coordinate
and apply Roth's theorem there. -/
theorem dense_stride :
    ∃ W : ℕ, 0 < W ∧ ∀ S T : Finset ℕ, S ⊆ Finset.range W → T ⊆ Finset.range W →
      W ≤ 2*S.card → W ≤ 2*T.card → ∃ b c d : ℕ, 0 < d ∧
        ∀ i : ℕ, i < 3 → b+i*d ∈ S ∧ c+i*d ∈ T := by
  classical
  let W := cornersTheoremBound ((1/8 : ℝ) / 3) + 1
  have pos : 0 < W := Nat.succ_pos _
  refine ⟨W,pos,?_⟩
  intro S T hs ht ds dt
  let shift (p : ℕ × ℕ) := p.1 + W - p.2
  have maps (p : ℕ × ℕ) (hp : p ∈ S ×ˢ T) : shift p ∈ Finset.range (2*W) := by
    have := Finset.mem_range.mp (hs (Finset.mem_product.mp hp).1)
    unfold shift
    exact Finset.mem_range.mpr (by omega)
  have mass : (Finset.range (2*W)).card • ((1/8 : ℝ)*W) ≤ ((S ×ˢ T).card : ℝ) := by
    rw [Finset.card_range, Finset.card_product, nsmul_eq_mul]
    push_cast
    have h : (W : ℝ)*W ≤ (2*(S.card : ℝ))*(2*T.card) := by
      exact_mod_cast Nat.mul_le_mul ds dt
    linarith
  obtain ⟨u,_,many⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps
    ⟨0,Finset.mem_range.mpr (by omega)⟩ mass
  let F := (S ×ˢ T).filter fun p => shift p = u
  let A := F.image Prod.fst
  have fiber (p : ℕ × ℕ) (hp : p ∈ F) :
      p.1 ∈ S ∧ p.2 ∈ T ∧ p.1 + W = u + p.2 := by
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨s,t⟩ := Finset.mem_product.mp mem
    have := Finset.mem_range.mp (ht t)
    unfold shift at eq
    exact ⟨s,t,by omega⟩
  have inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro p hp q hq eq
    have := (fiber p hp).2.2
    have := (fiber q hq).2.2
    exact Prod.ext eq (by omega)
  have lift (x : ℕ) (hx : x ∈ A) : x ∈ S ∧ ∃ y ∈ T, x + W = u + y := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(fiber p hp).1,p.2,(fiber p hp).2⟩
  have dense : (1/8 : ℝ)*W ≤ A.card := by
    unfold A
    rw [Finset.card_image_of_injOn inj]
    exact many
  have notfree := roth_3ap_theorem_nat _ (by norm_num : (0 : ℝ) < 1/8)
    (show cornersTheoremBound ((1/8 : ℝ)/3) ≤ W from Nat.le_succ _)
    A (fun x hx => hs (lift x hx).1) dense
  have find : ∃ b d : ℕ, 0 < d ∧ b ∈ A ∧ b+d ∈ A ∧ b+2*d ∈ A := by
    by_contra none
    apply notfree
    intro x hx y hy z hz eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact none ⟨x,y-x,by omega,hx,by rwa [show x+(y-x) = y by omega],
        by rwa [show x+2*(y-x) = z by omega]⟩
    · exact none ⟨z,y-z,by omega,hz,by rwa [show z+(y-z) = y by omega],
        by rwa [show z+2*(y-z) = x by omega]⟩
  obtain ⟨b,d,hd,h0,h1,h2⟩ := find
  obtain ⟨_,c,_,ec⟩ := lift b h0
  refine ⟨b,c,d,hd,?_⟩
  intro i hi
  have mem : b+i*d ∈ A := by
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · simpa using h0
    · simpa using h1
    · exact h2
  obtain ⟨s,y,t,e⟩ := lift _ mem
  exact ⟨s,by rwa [show c+i*d = y by omega]⟩

end Erdos195
