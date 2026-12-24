module

public import Erdos195.LeadSwitch

@[expose] public section

namespace Erdos195

/-- Without a common cross-parity gap, the global magnitude record
eventually stays in one parity. Every sufficiently large point in the
other parity trails that record by a factor of at least 3/2 up to rounding. -/
theorem permanent_lead {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) {N K : ℕ}
    (miss : ¬ ∃ n, CrossGap f N K n) :
    ∃ a T : ℤ, 0 ≤ T ∧ ∀ b : ℤ, b%2 ≠ a%2 → T < |b| →
      ∃ p : ℤ, p%2 = a%2 ∧ f.symm p < f.symm b ∧ 3*|b| ≤ 2*|p|+2 ∧
        ∀ z, f.symm z < f.symm b → |z| ≤ |p| := by
  let R := max N (rankGrowth f 2)
  let M := (Finset.range (R+1)).sup (fun i => (f i).natAbs)
  let L := max (K : ℤ) M
  have hL : K ≤ L := le_max_left _ _
  have large (z : ℤ) (hz : L < |z|) : R < f.symm z := by
    by_contra! h
    have hm : (f (f.symm z)).natAbs ≤ M :=
      Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_range.mpr (by omega))
    rw [f.apply_symm_apply] at hm
    rw [← Int.natCast_natAbs] at hz
    unfold L at hz
    omega
  have late (z : ℤ) (hz : L < |z|) := (le_max_right N (rankGrowth f 2)).trans_lt (large z hz)
  have hN (z : ℤ) (hz : L < |z|) := (le_max_left N (rankGrowth f 2)).trans_lt (large z hz)
  let D := 1000*(L+10)+1
  let t := f.symm D
  have mem : t ∈ Finset.range (t+1) := Finset.mem_range.mpr (by omega)
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image (Finset.range (t+1)) (fun i => |f i|) ⟨t,mem⟩
  let a := f i
  have ha : 1000*(L+10) < |a| := by
    have ht : |f (f.symm D)| ≤ |a| := hmax t mem
    rw [f.apply_symm_apply] at ht
    have := le_abs_self D
    unfold D at *
    omega
  have base (z : ℤ) (hz : f.symm z ≤ t) : |z| ≤ |a| := by
    have hh := hmax (f.symm z) (Finset.mem_range.mpr (by omega))
    simpa [a] using hh
  have lead (n : ℕ) (hn : t ≤ n) :
      ∃ p : ℤ, p%2 = a%2 ∧ f.symm p ≤ n ∧ |a| ≤ |p| ∧
        ∀ z, f.symm z ≤ n → |z| ≤ |p| := by
    induction hn with
    | refl =>
      refine ⟨a,rfl,?_,le_rfl,base⟩
      unfold a
      rw [f.symm_apply_apply]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    | @step n _ ih =>
      obtain ⟨p,hp,rp,ap,prev⟩ := ih
      let b := f (n+1)
      have rb : f.symm b = n+1 := f.symm_apply_apply _
      have bound (z : ℤ) (hz : f.symm z ≤ n+1) : |z| ≤ |p| ∨ z = b := by
        rcases lt_or_eq_of_le hz with h|h
        · exact .inl (prev z (by omega))
        · exact .inr (f.symm.injective (h.trans rb.symm))
      rcases le_or_gt |b| |p| with h|h
      · refine ⟨p,hp,by omega,ap,fun z hz => ?_⟩
        rcases bound z hz with he|rfl
        · exact he
        · exact h
      have eq : p%2 = b%2 := by
        by_contra ne
        exact no_lead_switch hno late hN hL miss (ha.trans_le ap)
          (fun z hz => prev z (by omega)) ne (by omega) h
      refine ⟨b,eq.symm.trans hp,rb.le,ap.trans h.le,fun z hz => ?_⟩
      rcases bound z hz with he|rfl
      · exact he.trans h.le
      · exact le_rfl
  refine ⟨a,|a|,abs_nonneg _,?_⟩
  intro b hb big
  have tb : t < f.symm b := lt_of_not_ge fun h => big.not_ge (base b h)
  obtain ⟨p,hp,rp,ap,prev⟩ := lead (f.symm b-1) (by omega)
  have pb : f.symm p < f.symm b := by omega
  have bound (z : ℤ) (hz : f.symm z < f.symm b) := prev z (by omega)
  have ne : p%2 ≠ b%2 := by omega
  have bp : |b| ≤ |p| := le_of_not_gt (no_lead_switch hno late hN hL miss
    (ha.trans_le ap) bound ne pb)
  refine ⟨p,hp,pb,?_,bound⟩
  by_contra! h
  have := cross_midpoints hno late hN hL miss (by omega) (by omega) ne.symm pb
    (fun z hz => by have := bound z hz; omega)
  omega

end Erdos195
