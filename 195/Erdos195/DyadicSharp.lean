module

public import Erdos195.Bilateral

@[expose] public section
namespace Erdos195

private def dyadicRank (x : ℤ) : ℕ :=
  [36,30,27,28,35,25,26,31,11,29,34,32,33,12,1,23,14,22,0,
   3,2,13,15,4,8,24,20,21,19,5,6,17,7,16,18,10,9].getD (x+18).toNat 37

private def safePair (x y : ℤ) : Prop :=
  (dyadicRank x = dyadicRank y → x = y) ∧
  (x ≠ 0 → dyadicRank 0 < dyadicRank x) ∧
  (|3*y-2*x| ≤ 18 → dyadicRank x < dyadicRank y →
    dyadicRank y < dyadicRank (2*y-x) → dyadicRank (2*y-x) < dyadicRank (3*y-2*x) → False)

private theorem dyadic_check (x y : ℤ) (hx : |x| ≤ 18) (hy : |y| ≤ 18) : safePair x y := by
  have finite : ∀ i j : Fin 37, safePair ((i.val : ℤ)-18) ((j.val : ℤ)-18) := by
    unfold safePair
    decide +kernel
  simp only [abs_eq_max_neg] at hx hy
  have h := finite ⟨(x+18).toNat,by omega⟩ ⟨(y+18).toNat,by omega⟩
  dsimp only at h
  rwa [show ((x+18).toNat : ℤ)-18 = x by omega,show ((y+18).toNat : ℤ)-18 = y by omega] at h

private theorem no_dyadic_drop {p : ℤ → ℕ}
    (h : ∀ i j k : Fin 10, 1 ≤ i.val → i.val < j.val → j.val < k.val →
      p k.val < p j.val → p j.val < p i.val → False) : ¬ RayDrop p 9 := by
  rintro ⟨i,j,k,hi,ij,jk,hk,a,b⟩
  have e := h ⟨i.toNat,by omega⟩ ⟨j.toNat,by omega⟩ ⟨k.toNat,by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  dsimp only at e
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ i), Int.toNat_of_nonneg (by omega : 0 ≤ j),
    Int.toNat_of_nonneg (by omega : 0 ≤ k)] at e
  exact e a b

/-- Two consecutive dyadic scales do not suffice on the finite grid.
The center comes first, but the forward ray misses at scale one and the
backward ray misses at scale two. -/
theorem two_scale_countermodel :
    ∃ p : ℤ → ℕ, (∀ x y, |x| ≤ 18 → |y| ≤ 18 → p x = p y → x = y) ∧
      (∀ x, |x| ≤ 18 → x ≠ 0 → p 0 < p x) ∧
      (∀ x y, |x| ≤ 18 → |y| ≤ 18 → |3*y-2*x| ≤ 18 →
        p x < p y → p y < p (2*y-x) → p (2*y-x) < p (3*y-2*x) → False) ∧
      ¬ RayDrop p 9 ∧ ¬ RayDrop (fun j => p (-2*j)) 9 := by
  exact ⟨dyadicRank,fun x y hx hy => (dyadic_check x y hx hy).1,
    fun x hx => (dyadic_check x x hx hx).2.1,
    fun x y hx hy => (dyadic_check x y hx hy).2.2,
    no_dyadic_drop (by decide +kernel), no_dyadic_drop (by decide +kernel)⟩

end Erdos195
