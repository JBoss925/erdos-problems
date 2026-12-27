module

public import Erdos195.Obstructions
public import Erdos195.ReflectedCover

@[expose] public section
namespace Erdos195

/-- The ordered prefix through index n agrees on its exposed pairs with
some global 3-AP-free order. The witness can change at every cut. -/
def AdaptiveCut (f : ℕ ≃ ℤ) (n : ℕ) : Prop :=
  ∃ R : ℤ → ℤ → Prop, ThreeAPFreeOrderOn Set.univ R ∧
    ∀ a b : ℤ, f.symm a < f.symm b → f.symm b ≤ n →
      n < f.symm (2*b-a) → n < f.symm (3*b-2*a) → R a b

private theorem top_parity {R : ℤ → ℤ → Prop} (h : ThreeAPFreeOrderOn Set.univ R)
    {x y : ℤ} (hx : R 0 x ∧ R 1 x) (hy : R 0 y ∧ R 1 y) : x%2 = y%2 := by
  have asymm {u v : ℤ} (a : R u v) (b : R v u) : False :=
    h.irrefl _ trivial (h.trans _ trivial _ trivial _ trivial a b)
  rcases threeAPFree_int_parity_separation h with e|o
  · have odd (z : ℤ) (hz : R 1 z) : z%2 ≠ 0 :=
      fun eq => asymm hz (e z 1 eq (by decide))
    have := odd x hx.2
    have := odd y hy.2
    omega
  · have even (z : ℤ) (hz : R 0 z) : z%2 = 0 :=
      by_contra fun ne => asymm hz (o 0 z (by decide) ne)
    exact (even x hx.1).trans (even y hy.1).symm

private theorem top_four {R : ℤ → ℤ → Prop} (h : ThreeAPFreeOrderOn Set.univ R)
    {x y : ℤ} (hx : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → R k x)
    (hy : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → R k y) : x%4 = y%4 := by
  have par := top_parity h ⟨hx 0 (by decide) (by decide),hx 1 (by decide) (by decide)⟩
    ⟨hy 0 (by decide) (by decide),hy 1 (by decide) (by decide)⟩
  let c := x%2
  let S := fun a b : ℤ => R (2*a+c) (2*b+c)
  have hs : ThreeAPFreeOrderOn Set.univ S := by
    refine ⟨fun _ _ => h.irrefl _ trivial,
      fun _ _ _ _ _ _ => h.trans _ trivial _ trivial _ trivial,?_,?_⟩
    · intro a _ b _
      rcases h.trichot (2*a+c) trivial (2*b+c) trivial with e|e|e
      · exact .inl (by omega)
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    · intro a d hd _ _ _ v
      apply h.no_3AP (2*a+c) (2*d) (by omega) trivial trivial trivial
      rw [show 2*a+c+2*d = 2*(a+d)+c by omega,
          show 2*a+c+2*(2*d) = 2*(a+2*d)+c by omega]
      exact v
  have lift (z : ℤ) (hz : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → R k z) (eq : z%2 = c) :
      S 0 (z/2) ∧ S 1 (z/2) := by
    unfold S
    rw [show 2*(z/2)+c = z by omega]
    exact ⟨hz _ (by omega) (by omega),hz _ (by omega) (by omega)⟩
  have := top_parity hs (lift x hx rfl) (lift y hy par.symm)
  omega

private theorem adaptive_extrema {f : ℕ ≃ ℤ} {n : ℕ} (cut : AdaptiveCut f n)
    {l u : ℤ} (hl : f.symm l ≤ n) (hu : f.symm u ≤ n)
    (range : ∀ z : ℤ, f.symm z ≤ n → l ≤ z ∧ z ≤ u)
    (seeds : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → f.symm k < f.symm l ∧ f.symm k < f.symm u) :
    l%4 = u%4 ∧ (f n)%2 = l%2 := by
  obtain ⟨R,h,ex⟩ := cut
  have left (a : ℤ) (ha : a < l) : n < f.symm a :=
    lt_of_not_ge fun le => ha.not_ge (range a le).1
  have right (a : ℤ) (ha : u < a) : n < f.symm a :=
    lt_of_not_ge fun le => ha.not_ge (range a le).2
  have both (k : ℤ) (a : 0 ≤ k) (b : k ≤ 3) : R k l ∧ R k u := by
    obtain ⟨p,q⟩ := seeds k a b
    obtain ⟨e,g⟩ := range k (p.le.trans hl)
    have := f.symm.injective.ne_iff.mp p.ne
    have := f.symm.injective.ne_iff.mp q.ne
    exact ⟨ex _ _ p hl (left _ (by omega)) (left _ (by omega)),
      ex _ _ q hu (right _ (by omega)) (right _ (by omega))⟩
  have eq := top_four h (fun k a b => (both k a b).1) (fun k a b => (both k a b).2)
  refine ⟨eq,?_⟩
  have hn : f.symm (f n) = n := f.symm_apply_apply n
  obtain ⟨lo,hi⟩ := range (f n) hn.le
  by_contra ne
  have nl : l ≠ f n := by omega
  have nu : u ≠ f n := by omega
  have pl := lt_of_le_of_ne (hl.trans hn.ge) (f.symm.injective.ne nl)
  have pu := lt_of_le_of_ne (hu.trans hn.ge) (f.symm.injective.ne nu)
  have sep (z : ℤ) (r : ∀ k : ℤ, 0 ≤ k → k ≤ 3 → R k z) (rz : R z (f n)) :
      (f n)%2 = z%2 := by
    have before (k : ℤ) (a : 0 ≤ k) (b : k ≤ 3) :=
      h.trans _ trivial _ trivial _ trivial (r k a b) rz
    exact top_parity h ⟨before 0 (by decide) (by decide),before 1 (by decide) (by decide)⟩
      ⟨r 0 (by decide) (by decide),r 1 (by decide) (by decide)⟩
  rcases lt_trichotomy (2*f n) (l+u) with e|e|e
  · have := sep u (fun k a b => (both k a b).2)
      (ex _ _ pu hn.le (left _ (by omega)) (left _ (by omega)))
    omega
  · omega
  · exact ne (sep l (fun k a b => (both k a b).1)
      (ex _ _ pl hn.le (right _ (by omega)) (right _ (by omega))))

private theorem prefix_ends (f : ℕ ≃ ℤ) (n : ℕ) :
    ∃ l u : ℤ, f.symm l ≤ n ∧ f.symm u ≤ n ∧
      ∀ z : ℤ, f.symm z ≤ n → l ≤ z ∧ z ≤ u := by
  let S := (Finset.range (n+1)).image f
  have mem (x : ℤ) : x ∈ S ↔ f.symm x ≤ n := by
    simp [S,Finset.mem_image,← Equiv.eq_symm_apply]
  have nz : S.Nonempty := ⟨f n,(mem _).mpr (by simp)⟩
  exact ⟨S.min' nz,S.max' nz,(mem _).mp (S.min'_mem nz),(mem _).mp (S.max'_mem nz),
    fun z hz => ⟨S.min'_le _ ((mem z).mpr hz),S.le_max' _ ((mem z).mpr hz)⟩⟩

private def EndsAgree (f : ℕ ≃ ℤ) (n : ℕ) : Prop :=
  ∀ l u : ℤ, f.symm l ≤ n → f.symm u ≤ n →
    (∀ z : ℤ, f.symm z ≤ n → l ≤ z ∧ z ≤ u) →
    (∀ k : ℤ, 0 ≤ k → k ≤ 3 → f.symm k < f.symm l ∧ f.symm k < f.symm u) →
    l%4 = u%4 ∧ (f n)%2 = l%2

private theorem ends_parity (f : ℕ ≃ ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → EndsAgree f n → EndsAgree f (n+1) →
      (f n)%2 = (f (n+1))%2 := by
  let m := f.symm 0 + f.symm 1 + f.symm 2 + f.symm 3
  obtain ⟨r,far⟩ := escape_prefix f m
  let N := max (f.symm (-(r : ℤ)-1)) (f.symm (r+1))
  have good (i : ℕ) (hi : N ≤ i) (h : EndsAgree f i) :
      ∃ l u : ℤ, f.symm l ≤ i ∧ f.symm u ≤ i ∧
        (∀ z : ℤ, f.symm z ≤ i → l ≤ z ∧ z ≤ u) ∧
        (f i)%2 = l%2 ∧ (f i)%2 = u%2 := by
    obtain ⟨l,u,hl,hu,range⟩ := prefix_ends f i
    have low := (range (-(r : ℤ)-1) ((le_max_left _ _).trans hi)).1
    have high := (range (r+1) ((le_max_right _ _).trans hi)).2
    have below := far l (by have := neg_le_abs l; omega)
    have above := far u (by have := le_abs_self u; omega)
    have seeds (k : ℤ) (a : 0 ≤ k) (b : k ≤ 3) :
        f.symm k < f.symm l ∧ f.symm k < f.symm u := by
      unfold m at below above
      interval_cases k <;> omega
    obtain ⟨eq,par⟩ := h l u hl hu range seeds
    exact ⟨l,u,hl,hu,range,par,by omega⟩
  refine ⟨N,?_⟩
  intro n hn h g
  obtain ⟨l,u,hl,hu,range,pl,pu⟩ := good n hn h
  obtain ⟨a,b,ha,hb,ran,pa,pb⟩ := good (n+1) (by omega) g
  have lo := (ran l (by omega)).1
  have hi := (ran u (by omega)).2
  by_cases h₁ : f.symm a ≤ n
  · have := (range a h₁).1
    omega
  by_cases h₂ : f.symm b ≤ n
  · have := (range b h₂).2
    omega
  have := f.symm.injective (show f.symm a = f.symm b by omega)
  have := (range l hl).2
  omega

/-- Arbitrarily late cuts have different endpoint residues modulo four
or a parity mismatch between the final input and the lower endpoint. -/
theorem late_bad_extrema (f : ℕ ≃ ℤ) (N : ℕ) :
    ∃ (n : ℕ) (l u : ℤ), N ≤ n ∧ f.symm l ≤ n ∧ f.symm u ≤ n ∧
      (∀ z : ℤ, f.symm z ≤ n → l ≤ z ∧ z ≤ u) ∧
      (∀ k : ℤ, 0 ≤ k → k ≤ 3 → f.symm k < f.symm l ∧ f.symm k < f.symm u) ∧
      (l%4 ≠ u%4 ∨ (f n)%2 ≠ l%2) := by
  by_contra! h
  have cert (n : ℕ) (hn : N ≤ n) : EndsAgree f n := fun l u => h n l u hn
  obtain ⟨M,trans⟩ := ends_parity f
  let k := max M N
  have stable (n : ℕ) (hn : k ≤ n) : (f k)%2 = (f n)%2 := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (trans n (by omega) (cert n (by omega)) (cert _ (by omega)))
  obtain ⟨r,far⟩ := escape_prefix f k
  let x := 2*(r : ℤ)+3-(f k)%2
  have h := stable (f.symm x) (far x (by have := le_abs_self x; unfold x at *; omega)).le
  rw [f.apply_symm_apply] at h
  unfold x at h
  omega

/-- Every sufficiently late change of parity defeats a global 3-free
comparison certificate at one of its two cuts. -/
theorem adaptive_cut_parity (f : ℕ ≃ ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → AdaptiveCut f n → AdaptiveCut f (n+1) →
      (f n)%2 = (f (n+1))%2 := by
  obtain ⟨N,h⟩ := ends_parity f
  exact ⟨N,fun n hn a b => h n hn (fun _ _ => adaptive_extrema a) (fun _ _ => adaptive_extrema b)⟩

/-- No listing admits adaptive global 3-free exposed-pair certificates
at every sufficiently late cut, even without requiring 4-AP avoidance. -/
theorem adaptive_cut_failure (f : ℕ ≃ ℤ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ¬ AdaptiveCut f n := by
  obtain ⟨n,l,u,hn,hl,hu,range,seeds,bad⟩ := late_bad_extrema f N
  refine ⟨n,hn,?_⟩
  intro cut
  have := adaptive_extrema cut hl hu range seeds
  omega

end Erdos195
