module

public import Erdos195.Consensus
public import Erdos195.ShellFusion
public import Erdos195.ReflectedCover

@[expose] public section
namespace Erdos195

/-- Every listing has arbitrarily distant triples with the two outer
points two units apart in value and the middle point of opposite parity. -/
theorem distant_bracket (g : ℕ ≃ ℤ) (A : ℤ) :
    ∃ x y : ℤ, A ≤ x ∧ A ≤ y ∧ y%2 ≠ x%2 ∧
      g.symm y < g.symm x ∧ g.symm x < g.symm (y+2) := by
  obtain ⟨x,z,ax,az,ne,h⟩ : ∃ x z : ℤ, A ≤ x ∧ A ≤ z ∧ z%2 ≠ x%2 ∧
      g.symm z < g.symm x := by
    rcases lt_or_gt_of_ne (g.symm.injective.ne (show A ≠ A+1 by omega)) with l|l
    · exact ⟨A+1,A,by omega,le_rfl,by omega,l⟩
    · exact ⟨A,A+1,le_rfl,by omega,by omega,l⟩
  obtain ⟨R,far⟩ := escape_prefix g (g.symm x)
  have ex : ∃ n : ℕ, g.symm x < g.symm (z+2*n) := by
    refine ⟨R+z.natAbs+1,far _ ?_⟩
    have := le_abs_self (z+2*((R+z.natAbs+1 : ℕ) : ℤ))
    omega
  let n := Nat.find ex
  have hit : g.symm x < g.symm (z+2*n) := Nat.find_spec ex
  have pos : 0 < n := by
    by_contra! e
    rw [show n = 0 by omega] at hit
    simp at hit
    omega
  have prev := Nat.find_min ex (show n-1 < n by omega)
  let y := z+2*((n-1 : ℕ) : ℤ)
  have diff : y ≠ x := by unfold y; omega
  refine ⟨x,y,ax,by unfold y; omega,by unfold y; omega,
    lt_of_le_of_ne (le_of_not_gt prev) (g.symm.injective.ne diff),?_⟩
  rwa [show y+2 = z+2*n by unfold y; omega]

/-- An opposite-parity comparison can change only at a boundary.
A bracket therefore forces a bad length computed from y alone. -/
theorem bracket_forces_length {f : ℕ ≃ ℤ} (s : ShellModel f) {x y : ℤ}
    (far : s.B 1 ≤ y) (ne : y%2 ≠ x%2)
    (l : f.symm y < f.symm x) (r : f.symm x < f.symm (y+2)) :
    BadLength f (2*(y/2)-1).natAbs := by
  have cmp (a b : ℤ) (p : a%2 ≠ b%2) (h : f.symm a < f.symm b) :
      s.m a ≤ s.m b ∧ (s.m a = s.m b → a%2 = s.pref (s.m a) 0) := by
    have t := s.order 0 a (b-a) (b-a) (by omega) (by simp)
    rw [show a+(b-a) = b by omega] at t
    refine ⟨(t h).1,fun e => ?_⟩
    have eq := (t h).2 e
    unfold centeredDigit at eq
    norm_num at eq
    omega
  obtain ⟨u,a⟩ := cmp y x ne l
  obtain ⟨v,b⟩ := cmp x (y+2) (by omega) r
  have change : s.m y < s.m (y+2) := by
    by_contra! rev
    have eq : s.m y = s.m x := by omega
    have t := a eq
    rw [eq] at t
    exact ne (t.trans (b (by omega)).symm)
  have mono : Monotone s.B := monotone_nat_of_le_succ fun i => by
    have := s.grow i
    have := s.pos i
    omega
  have lower := s.up y
  have upper := (mono (show s.m y+1 ≤ s.m (y+2) from change)).trans (s.lo _ (by omega))
  have := s.pos 0
  have : 8*s.B 0 ≤ s.B 1 := s.grow 0
  have yp : 0 ≤ y := by omega
  rw [abs_of_nonneg yp] at lower
  rw [abs_of_nonneg (by omega : 0 ≤ y+2)] at upper
  have j : 0 < s.m y := by
    by_contra! no
    rw [show s.m y = 0 by omega] at lower
    exact far.not_gt lower
  have bd : s.B 1 ≤ s.B (s.m y) := mono j
  let d := 2*(y/2)-1
  obtain ⟨a,_,h,k,w⟩ := shell_annulus s.pos s.grow s.up s.lo s.flip s.bits s.order j
    (by norm_num; omega) (show d%2 = 1 by unfold d; omega)
    (show d = 2^0*d by simp) (by unfold d; omega) (by unfold d; omega)
  exact ⟨a,d,rfl,h,k,w⟩

/-- For every target listing, an arbitrarily distant comparison has
at least floor(n/2) dissenters. This includes targets chosen after
seeing the whole family and requires no agreement at small values. -/
theorem shell_vote_split {n : ℕ} (F : Fin n → (ℕ ≃ ℤ))
    (s : ∀ i, ShellModel (F i))
    (disj : ∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j)
    (g : ℕ ≃ ℤ) (A : ℤ) :
    ∃ x y : ℤ, A ≤ x ∧ A ≤ y ∧ g.symm x < g.symm y ∧
      n/2 ≤ (dissenters F x y).card := by
  let bound := fun i => ((s i).B 1).natAbs
  obtain ⟨x,y,hx,hy,ne,l,r⟩ := distant_bracket g (max A (Finset.univ.sup bound : ℕ))
  have far (i : Fin n) : (s i).B 1 ≤ y := by
    have h : bound i ≤ Finset.univ.sup bound := Finset.le_sup (f := bound) (Finset.mem_univ i)
    unfold bound at *
    omega
  let U := dissenters F y x ∪ dissenters F x (y+2)
  have bad (i : Fin n) (hi : i ∈ Finset.univ \ U) :
      BadLength (F i) (2*(y/2)-1).natAbs := by
    simp [U,dissenters] at hi
    exact bracket_forces_length (s i) (far i) ne hi.1 hi.2
  have few : (Finset.univ \ U).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    exact fun i hi j hj => disj _ _ _ (bad i hi) (bad j hj)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,Fintype.card_fin] at few
  have h : U.card ≤ (dissenters F y x).card + (dissenters F x (y+2)).card :=
    Finset.card_union_le _ _
  by_cases e : n/2 ≤ (dissenters F y x).card
  · exact ⟨y,x,by omega,by omega,l,e⟩
  · exact ⟨x,y+2,by omega,by omega,r,by omega⟩

theorem shell_no_consensus {n k : ℕ} (size : 3*k+2 ≤ n) (F : Fin n → (ℕ ≃ ℤ))
    (s : ∀ i, ShellModel (F i))
    (disj : ∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j) :
    ¬ ∀ x y : ℤ, x ≠ y → consensusBefore F k x y ∨ consensusBefore F k y x := by
  intro agree
  obtain ⟨g,iso⟩ := consensus_listing size F agree
  obtain ⟨x,y,_,_,h,d⟩ := shell_vote_split F s disj g 0
  have le : (dissenters F x y).card ≤ k := (iso _ _).mp h
  omega

end Erdos195
