module

public import Erdos195.AdaptiveCut
public import Erdos195.TailParityRigidity
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- An exposed comparison followed by an entire unplaced ray. -/
def OpenRayEdge (U : Set ℤ) (R : ℤ → ℤ → Prop) (a b : ℤ) : Prop :=
  R (3*b-2*a) (2*b-a) ∧ ∀ i : ℤ, 0 ≤ i → 2*b-a+i*(b-a) ∈ U

/-- On both ends of a cofinite set the same parity must lead all
such edges. The interior of the set need not support any comparisons. -/
theorem open_ray_parity {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (ord : ThreeAPFreeOrderOn U R) (K : ℤ) (hk : 0 ≤ K)
    (pos : ∀ z : ℤ, K ≤ z → z ∈ U) (neg : ∀ z : ℤ, z ≤ -K → z ∈ U) :
    ∃ p : ℤ, ∀ a b : ℤ, a%2 ≠ b%2 → OpenRayEdge U R a b → b%2 = p := by
  have far (a b : ℤ) (ne : a%2 ≠ b%2) (h : OpenRayEdge U R a b) :
      ∃ x y : ℤ, x%2 = a%2 ∧ y%2 = b%2 ∧ R y x ∧
        ((K ≤ x ∧ K ≤ y ∧ K ≤ 2*y-x) ∨ (x ≤ -K ∧ y ≤ -K ∧ 2*y-x ≤ -K)) := by
    let d := b-a
    let z (i : ℤ) := 2*b-a+i*d
    have nz : d ≠ 0 := by unfold d; omega
    have prop (n : ℕ) : R (z (2*n)+d) (z (2*n)) := by
      induction n with
      | zero =>
        simpa [z,d,show 2*b-a+(b-a) = 3*b-2*a by omega] using h.1
      | succ n ih =>
        have mem (j : ℤ) (hj : 0 ≤ j) : z (2*n)+j*d ∈ U := by
          rw [show z (2*n)+j*d = z (2*n+j) by unfold z; ring]
          exact h.2 _ (by omega)
        have v := (threeAPFree_adjacent_parity_lock ord nz (h.2 (2*n) (by omega))
          (by simpa [d,z] using mem 1 (by decide)) (mem 2 (by decide)) (mem 3 (by decide))).2 ih
        change R (z _+d) (z _)
        rw [show z (2*((n+1 : ℕ) : ℤ)) = z (2*n)+2*d by unfold z; push_cast; ring]
        rw [show z (2*n)+2*d+d = z (2*n)+3*d by ring]
        exact v
    let n := (K+|2*b-a|).toNat
    have big : K+|2*b-a| ≤ (n : ℤ) := by unfold n; omega
    have id : z (2*n) = 2*b-a+2*(n*d) := by unfold z; ring
    refine ⟨_,_,?_,?_,prop n,?_⟩
    · omega
    · have : d = b-a := rfl
      omega
    · have := le_abs_self (2*b-a)
      have := neg_le_abs (2*b-a)
      rcases lt_or_gt_of_ne nz with sm|lg
      · have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (Int.natCast_nonneg n)
        right; omega
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (Int.natCast_nonneg n)
        left; omega
  have asym (x y : ℤ) (hx : x ∈ U) (hy : y ∈ U) (e : R y x) (g : R x y) :=
    ord.irrefl _ hy (ord.trans _ hy _ hx _ hy e g)
  rcases threeAPFree_two_ray_parity_lock ord hk pos neg with ⟨l,r⟩|⟨l,r⟩
  · refine ⟨0,?_⟩
    intro a b ne h
    obtain ⟨x,y,ex,ey,e,bd⟩ := far a b ne h
    by_contra no
    rcases bd with ⟨u,v,w⟩|⟨u,v,w⟩
    · exact asym x y (pos x u) (pos y v) e (l x y u v w (by omega) (by omega))
    · exact asym x y (neg x u) (neg y v) e (r x y u v w (by omega) (by omega))
  · refine ⟨1,?_⟩
    intro a b ne h
    obtain ⟨x,y,ex,ey,e,bd⟩ := far a b ne h
    by_contra no
    rcases bd with ⟨u,v,w⟩|⟨u,v,w⟩
    · exact asym x y (pos x u) (pos y v) e (l y x v u w (by omega) (by omega))
    · exact asym x y (neg x u) (neg y v) e (r y x v u w (by omega) (by omega))

private theorem second_bit {U : Set ℤ} {R : ℤ → ℤ → Prop}
    (ord : ThreeAPFreeOrderOn U R) (K : ℤ) (hk : 0 ≤ K)
    (pos : ∀ z : ℤ, K ≤ z → z ∈ U) (neg : ∀ z : ℤ, z ≤ -K → z ∈ U)
    (c : ℤ) (hc : 0 ≤ c ∧ c ≤ 1) :
    ∃ q : ℤ, ∀ b : ℤ, b%2 = c →
      (∀ a : ℤ, 0 ≤ a → a ≤ 3 → OpenRayEdge U R a b) → (b/2)%2 = q := by
  let g (z : ℤ) := 2*z+c
  let V := {z : ℤ | g z ∈ U}
  let T := fun x y => R (g x) (g y)
  have h : ThreeAPFreeOrderOn V T := by
    refine ⟨fun _ hx => ord.irrefl _ hx,fun _ hx _ hy _ hz => ord.trans _ hx _ hy _ hz,?_,?_⟩
    · intro x hx y hy
      exact (ord.trichot _ hx _ hy).imp (by unfold g; omega) id
    · intro a d hd u v w chain
      have e : g (a+d) = g a + 2*d := by unfold g; ring
      have e' : g (a+2*d) = g a + 2*(2*d) := by unfold g; ring
      change g (a+d) ∈ U at v
      change g (a+2*d) ∈ U at w
      unfold T at chain
      rw [e] at v chain
      rw [e'] at w chain
      exact ord.no_3AP _ _ (by omega : 2*d ≠ 0) u v w chain
  obtain ⟨q,sign⟩ := open_ray_parity h (K+1) (by omega)
    (fun z hz => pos (g z) (by unfold g; omega)) (fun z hz => neg (g z) (by unfold g; omega))
  refine ⟨q,?_⟩
  intro b hb edges
  let a := 1-(b/2)%2
  have e : b = g (b/2) := by unfold g; omega
  have edge := edges (g a) (by unfold g a; omega) (by unfold g a; omega)
  rw [e] at edge
  apply sign a _ (by unfold a; omega)
  constructor
  · unfold T g
    unfold g at edge
    convert edge.1 using 1 <;> ring
  · intro i hi
    change g _ ∈ U
    unfold g at edge ⊢
    convert edge.2 i hi using 1; ring

/-- At arbitrarily late cuts, even the two exterior rays taken together
cannot be ordered 3-AP-freely while respecting the forced comparisons.
No hypothesis on the listing or on the unplaced interior points is needed. -/
theorem exterior_obstruction (f : ℕ ≃ ℤ) (N : ℕ) :
    ∃ (n : ℕ) (l u : ℤ), N ≤ n ∧ f.symm l ≤ n ∧ f.symm u ≤ n ∧
      (∀ z : ℤ, f.symm z ≤ n → l ≤ z ∧ z ≤ u) ∧
      ∀ (U : Set ℤ) (R : ℤ → ℤ → Prop),
      (∀ z : ℤ, z < l ∨ u < z → z ∈ U) →
      ThreeAPFreeOrderOn U R →
      (∀ y x : ℤ, y ∈ U → x ∈ U → ForcedEdge f (n+1) y x → R y x) → False := by
  obtain ⟨n,l,u,hn,hl,hu,bd,seed,bad⟩ := late_bad_extrema f N
  refine ⟨n,l,u,hn,hl,hu,bd,?_⟩
  intro U R ext ord compat
  let K := |l|+|u|+1
  have := abs_nonneg l
  have := abs_nonneg u
  have := neg_le_abs l
  have := le_abs_self u
  have hk : 0 ≤ K := by unfold K; omega
  have pos (z : ℤ) (hz : K ≤ z) := ext z (.inr (by unfold K at hz; omega))
  have neg (z : ℤ) (hz : z ≤ -K) := ext z (.inl (by unfold K at hz; omega))
  obtain ⟨p,sign⟩ := open_ray_parity ord K hk pos neg
  have force (a b : ℤ) (ab : f.symm a < f.symm b) (bn : f.symm b ≤ n)
      (out : 2*b-a < l ∨ u < 2*b-a) : OpenRayEdge U R a b := by
    obtain ⟨lo,hi⟩ := bd b bn
    have far (i : ℤ) (nonneg : 0 ≤ i) :
        2*b-a+i*(b-a) < l ∨ u < 2*b-a+i*(b-a) := by
      rcases out with h|h
      · have := mul_nonpos_of_nonneg_of_nonpos nonneg (by omega : b-a ≤ 0)
        omega
      · have := mul_nonneg nonneg (by omega : 0 ≤ b-a)
        omega
    have last := far 1 (by decide)
    rw [show 2*b-a+1*(b-a) = 3*b-2*a by omega] at last
    have miss (z : ℤ) (hz : z < l ∨ u < z) : inUnplaced f (n+1) z := by
      unfold inUnplaced
      by_contra! earlier
      obtain ⟨_,_⟩ := bd z (by omega)
      omega
    exact ⟨compat _ _ (ext _ last) (ext _ out)
      ⟨miss _ last,miss _ out,a,b,ab,by omega,rfl,rfl⟩,fun i hi => ext _ (far i hi)⟩
  have edges (k : ℤ) (a : 0 ≤ k) (b : k ≤ 3) :
      OpenRayEdge U R k l ∧ OpenRayEdge U R k u := by
    obtain ⟨s,t⟩ := seed k a b
    obtain ⟨_,_⟩ := bd k (s.le.trans hl)
    have := f.symm.injective.ne_iff.mp s.ne
    have := f.symm.injective.ne_iff.mp t.ne
    exact ⟨force _ _ s hl (by omega),force _ _ t hu (by omega)⟩
  have le := sign (1-l%2) l (by omega) (edges _ (by omega) (by omega)).1
  have ue := sign (1-u%2) u (by omega) (edges _ (by omega) (by omega)).2
  obtain ⟨q,second⟩ := second_bit ord K hk pos neg p (by omega)
  have := second l le (fun k a b => (edges k a b).1)
  have := second u ue (fun k a b => (edges k a b).2)
  have hn' : f.symm (f n) = n := f.symm_apply_apply n
  have ne : (f n)%2 ≠ p := by omega
  have small (x : ℤ) (hx : f.symm x ≤ n) (e : x%2 = p) : f.symm x < f.symm (f n) :=
    lt_of_le_of_ne (by omega) (f.symm.injective.ne (by omega))
  rcases lt_or_ge (2*f n) (l+u) with h|h
  · exact ne (sign u _ (by omega) (force u _ (small u hu ue) hn'.le (by omega)))
  · exact ne (sign l _ (by omega) (force l _ (small l hl le) hn'.le (by omega)))

end Erdos195
