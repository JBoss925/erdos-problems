module

public import Erdos195.ThreeBandGrid
public import Erdos195.BandExtend

@[expose] public section
namespace Erdos195

/-- No restrictions on the order inside a band. An arbitrary center
and unclassified points near each boundary are allowed. -/
theorem three_radial_cuts {f : ℕ ≃ ℤ} {a r : ℤ} (pos : 0 < r)
    (cuts : ∀ j : ℕ, j < 3 →
      RadialSeparation f a (5^(j+2)*r-r) (5^(j+2)*r+r)) :
    HasMonotoneAP f 4 :=
  band_grid_slack three_band_grid pos cuts

/-- Unconditionally, in every avoiding listing, one of these three
annuli witnesses an inversion across the full boundary layer. -/
theorem radial_inversion_three {f : ℕ ≃ ℤ} (avoid : ¬ HasMonotoneAP f 4)
    (a r : ℤ) (pos : 0 < r) :
    ∃ j : ℕ, j < 3 ∧ ∃ x y : ℤ, |x-a| ≤ 5^(j+2)*r-r ∧
      5^(j+2)*r+r ≤ |y-a| ∧ f.symm y < f.symm x := by
  by_contra! no
  apply avoid
  apply three_radial_cuts (a := a) pos
  intro j hj x y l u
  exact lt_of_le_of_ne (no j hj x y l u) (f.symm.injective.ne (by rintro rfl; omega))

/-- Discarding any finite number of early boundaries cannot repair
a merge that keeps the common power-five prefixes. -/
theorem eventual_radial_obstruction {f : ℕ ≃ ℤ} (N : ℕ)
    (cuts : ∀ n : ℕ, N ≤ n → ∀ x y : ℤ, |x| < 5^(n+1) → 5^(n+1) ≤ |y| →
      f.symm x < f.symm y) : HasMonotoneAP f 4 :=
  band_grid_eventual three_band_grid N cuts

theorem radial_bands_force_four {f : ℕ ≃ ℤ} (bands : RespectsBands f radialIndex) :
    HasMonotoneAP f 4 := by
  apply eventual_radial_obstruction 0
  intro n _ x y lo hi
  have l := (radialIndex_le x n).mpr lo
  have u := (radialIndex_le y n).not.mpr (not_lt.mpr hi)
  by_contra! rev
  have := bands y x (lt_of_le_of_ne rev (f.symm.injective.ne (by rintro rfl; omega)))
  omega

/-- Compatible adjacent orders cannot be continued indefinitely. -/
theorem no_radial_path :
    ¬ ∃ q : ℕ → ℤ → ℕ,
      (∀ i, Set.InjOn (q i) {x | radialIndex x = i}) ∧
      ∀ i, RadialTransition i (q i) (q (i+1)) := by
  rw [← radial_path_iff]
  rintro ⟨f,bands,avoid⟩
  exact avoid (radial_bands_force_four bands)

end Erdos195
