module

public import Erdos195.TwoPattern
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos195

/-- The grid at level n is the window of radius 3780 dilated by 11341^n.
The ratio exceeds three times the radius. -/
def shellValue (n : ℕ) (x : ℤ) : ℤ := 11341^n * x

/-- Only zero is shared between levels. Give it the canonical level zero. -/
def shellDomain : Set ℤ :=
  {z | ∃ (n : ℕ) (x : ℤ), |x| ≤ 3780 ∧ (x = 0 → n = 0) ∧ z = shellValue n x}

private theorem shell_small {n m : ℕ} {x : ℤ} (lt : n < m) (hx : |x| ≤ 3780) :
    3 * |shellValue n x| < (11341 : ℤ)^m := by
  have bound := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 11341) lt
  rw [pow_succ] at bound
  have pos : (0 : ℤ) < 11341^n := by positivity
  unfold shellValue
  rw [abs_mul,abs_of_pos pos]
  linarith only [bound,pos,mul_le_mul_of_nonneg_left hx pos.le]

private theorem shell_large (n : ℕ) {x : ℤ} (hx : x ≠ 0) :
    (11341 : ℤ)^n ≤ |shellValue n x| := by
  have pos : (0 : ℤ) < 11341^n := by positivity
  unfold shellValue
  rw [abs_mul,abs_of_pos pos]
  exact le_mul_of_one_le_right pos.le (abs_pos.mpr hx)

private theorem shell_separated {n m : ℕ} {x y : ℤ} (lt : n < m)
    (hx : |x| ≤ 3780) (hy : y ≠ 0) : |shellValue n x| < |shellValue m y| := by
  have := shell_small lt hx
  have := shell_large m hy
  have := abs_nonneg (shellValue n x)
  omega

/-- A nondecreasing sequence of three levels supporting an arithmetic
progression stays in a single level, except possibly for an initial zero. -/
private theorem shell_three {n m k : ℕ} {x y z : ℤ} (nm : n ≤ m) (mk : m ≤ k)
    (hx : |x| ≤ 3780) (hy : |y| ≤ 3780) (nz : z ≠ 0)
    (ap : shellValue n x + shellValue k z = 2 * shellValue m y) :
    m = k ∧ (n = m ∨ x = 0) := by
  have eq : m = k := by
    by_contra ne
    have lt := lt_of_le_of_ne mk ne
    have a := shell_small (nm.trans_lt lt) hx
    have b := shell_small lt hy
    have c := shell_large k nz
    simp only [abs_eq_max_neg] at a b c
    omega
  subst k
  refine ⟨rfl,?_⟩
  by_cases e : n = m
  · exact Or.inl e
  right
  by_contra ne
  have same : shellValue n x = shellValue m (2*y-z) := by
    unfold shellValue at *
    linarith only [ap]
  have nonzero : 2*y-z ≠ 0 := by
    intro h
    rw [h] at same
    exact (mul_ne_zero (by positivity : (11341 : ℤ)^n ≠ 0) ne)
      (by simpa [shellValue] using same)
  exact (shell_separated (lt_of_le_of_ne nm e) hx nonzero).ne (congrArg abs same)

private abbrev ShellPoint :=
  {v : ℕ × ℤ // |v.2| ≤ 3780 ∧ (v.2 = 0 → v.1 = 0)}

private def pointValue (v : ShellPoint) := shellValue v.val.1 v.val.2

private theorem point_injective : Function.Injective pointValue := by
  intro v w e
  obtain ⟨⟨n,x⟩,hx,h0⟩ := v
  obtain ⟨⟨m,y⟩,hy,h1⟩ := w
  change shellValue n x = shellValue m y at e
  dsimp only at hx hy h0 h1
  rcases lt_trichotomy n m with lt|eq|gt
  · exact ((shell_separated lt hx (show y ≠ 0 by intro h; have := h1 h; omega)).ne
      (congrArg abs e)).elim
  · subst m
    have := mul_left_cancel₀ (by positivity : (11341 : ℤ)^n ≠ 0) e
    subst y
    rfl
  exact ((shell_separated gt hy (show x ≠ 0 by intro h; have := h0 h; omega)).ne
    (congrArg abs e.symm)).elim

/-- Independent finite orders may be used on successive levels. Each must
avoid monotone 4-APs including the origin and give zero the first rank. -/
theorem glue_shell_orders (q : ℕ → ℤ → ℕ) (B : ℕ) (zero : ∀ n, q n 0 = 0)
    (bound : ∀ n x, |x| ≤ 3780 → q n x < B)
    (inj : ∀ n x y, |x| ≤ 3780 → |y| ≤ 3780 → q n x = q n y → x = y)
    (free : ∀ n x y z w, |x| ≤ 3780 → |y| ≤ 3780 → |z| ≤ 3780 → |w| ≤ 3780 →
      x+z = 2*y → y+w = 2*z → q n x < q n y → q n y < q n z → q n z < q n w → False) :
    ∃ p : ℤ → ℕ, Set.InjOn p shellDomain ∧ p 0 = 0 ∧
      (∀ a ∈ shellDomain, ∀ b ∈ shellDomain, ∀ c ∈ shellDomain, ∀ d ∈ shellDomain,
        a+c = 2*b → b+d = 2*c → p a < p b → p b < p c → p c < p d → False) ∧
      ∀ (n : ℕ) (x : ℤ), |x| ≤ 3780 → (x = 0 → n = 0) →
        p (shellValue n x) = n*B+q n x := by
  classical
  let rank := fun v : ShellPoint => v.val.1*B+q v.val.1 v.val.2
  let p := Function.extend pointValue rank (fun _ => 0)
  have formula (n : ℕ) (x : ℤ) (hx : |x| ≤ 3780) (h : x = 0 → n = 0) :
      p (shellValue n x) = n*B+q n x :=
    point_injective.extend_apply rank (fun _ => 0) ⟨(n,x),hx,h⟩
  have z0 : p 0 = 0 := by simpa [shellValue,zero] using formula 0 0 (by decide) (fun _ => rfl)
  have mono {n m : ℕ} {x y : ℤ} (hy : |y| ≤ 3780)
      (h : n*B+q n x ≤ m*B+q m y) : n ≤ m := by
    by_contra! gt
    have := bound m y hy
    have le := Nat.mul_le_mul_right B (show m+1 ≤ n from gt)
    rw [Nat.add_mul,one_mul] at le
    omega
  refine ⟨p,?_,z0,?_,formula⟩
  · rintro _ ⟨n,x,hx,h0,rfl⟩ _ ⟨m,y,hy,h1,rfl⟩ eq
    rw [formula n x hx h0,formula m y hy h1] at eq
    have same := le_antisymm (mono hy eq.le) (mono hx eq.ge)
    subst m
    rw [inj n x y hx hy (by omega)]
  rintro _ ⟨n,x,hx,h0,rfl⟩ _ ⟨m,y,hy,h1,rfl⟩ _ ⟨k,z,hz,h2,rfl⟩ _ ⟨l,w,hw,h3,rfl⟩
    ap ap' xy yz zw
  have yn : y ≠ 0 := by intro e; simp [e,shellValue,z0] at xy
  have zn : z ≠ 0 := by intro e; simp [e,shellValue,z0] at yz
  have wn : w ≠ 0 := by intro e; simp [e,shellValue,z0] at zw
  rw [formula n x hx h0,formula m y hy h1] at xy
  rw [formula m y hy h1,formula k z hz h2] at yz
  rw [formula k z hz h2,formula l w hw h3] at zw
  obtain ⟨eq,e⟩ := shell_three (mono hy xy.le) (mono hz yz.le) hx hy zn ap
  have eq' := (shell_three (mono hz yz.le) (mono hw zw.le) hy hz wn ap').1
  subst l
  subst k
  have pos : (11341 : ℤ)^m ≠ 0 := by positivity
  have same : shellValue n x = shellValue m x := by
    rcases e with rfl|rfl <;> simp [shellValue]
  rw [same] at ap
  unfold shellValue at ap ap'
  apply free m x y z w hx hy hz hw
  · apply mul_left_cancel₀ pos
    linarith only [ap]
  · apply mul_left_cancel₀ pos
    linarith only [ap']
  · rcases e with rfl|rfl
    · omega
    rw [zero]
    exact lt_of_le_of_ne (by omega) (fun e => yn (inj m y 0 hy hx (by rw [zero]; exact e.symm)))
  · omega
  · omega

/-- Infinitely many copies of the record test can coexist with the
same two-pattern rule on a sparse domain. The ordering is constrained
only on this domain, which omits the integers between the levels. -/
theorem sparse_switch_model :
    ∃ p : ℤ → ℕ, Set.InjOn p shellDomain ∧ p 0 = 0 ∧
      (∀ a ∈ shellDomain, ∀ b ∈ shellDomain, ∀ c ∈ shellDomain, ∀ d ∈ shellDomain,
        a+c = 2*b → b+d = 2*c → p a < p b → p b < p c → p c < p d → False) ∧
      ∀ n : ℕ,
        (∀ y ∈ shellDomain, shellValue n 420 < y → p (shellValue n 420) < p y) ∧
        ∀ d : ℤ, d ≠ 0 → 9*|d| ≤ 3780 →
          let q := fun j => p (shellValue n (j*d))
          if d = 70 ∨ d = 105 then q 7 < q 3 ∧ q 3 < q 2
          else q 9 < q 6 ∧ q 6 < q 4 := by
  obtain ⟨q,z,_,rec420,inj,free,steps⟩ := two_pattern_model 3780 le_rfl
  let B := (Finset.Icc (-3780 : ℤ) 3780).sup q + 1
  have bound (x : ℤ) (hx : |x| ≤ 3780) : q x < B :=
    Nat.lt_succ_of_le (Finset.le_sup (f := q) (Finset.mem_Icc.mpr (abs_le.mp hx)))
  obtain ⟨p,ip,zp,fp,formula⟩ := glue_shell_orders (fun _ => q) B (fun _ => z)
    (fun _ => bound) (fun _ => inj) (fun _ => free)
  refine ⟨p,ip,zp,fp,fun n => ⟨?_,?_⟩⟩
  · rintro _ ⟨m,y,hy,h0,rfl⟩ lt
    have pos : 0 < shellValue n 420 := by unfold shellValue; positivity
    have yn : y ≠ 0 := fun e => (pos.trans lt).ne (by simp [shellValue,e])
    rw [formula n 420 (by decide) (by simp),formula m y hy h0]
    rcases lt_trichotomy m n with l|rfl|g
    · have sep := shell_separated l hy (show (420 : ℤ) ≠ 0 by decide)
      rw [abs_of_pos pos,abs_of_pos (pos.trans lt)] at sep
      omega
    · have ne : y ≠ 420 := by intro e; subst y; exact lt_irrefl _ lt
      exact Nat.add_lt_add_left (rec420 y hy yn ne) _
    · have b := bound 420 (by decide)
      have le := Nat.mul_le_mul_right B (show n+1 ≤ m from g)
      rw [Nat.add_mul,one_mul] at le
      omega
  intro d hd size q'
  have eq (j : ℤ) (hj : 1 ≤ j ∧ j ≤ 9) : q' j = n*B+q (j*d) := by
    apply formula
    · rw [abs_mul,abs_of_pos (show 0 < j by omega)]
      exact (mul_le_mul_of_nonneg_right hj.2 (abs_nonneg _)).trans size
    · exact fun e => (mul_ne_zero (by omega : j ≠ 0) hd e).elim
  have h := steps d hd size
  split_ifs at h ⊢
  · rw [eq 7 (by decide),eq 3 (by decide),eq 2 (by decide)]
    omega
  · rw [eq 9 (by decide),eq 6 (by decide),eq 4 (by decide)]
    omega

theorem sparse_omission : (3781 : ℤ) ∉ shellDomain := by
  rintro ⟨n,x,hx,_,e⟩
  by_cases h : n = 0
  · subst n
    simp [shellValue] at e
    rw [abs_eq_max_neg] at hx
    omega
  have ne : x ≠ 0 := by intro a; simp [a,shellValue] at e
  have lo := shell_large n ne
  rw [← e] at lo
  have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 11341) (show 1 ≤ n by omega)
  norm_num at lo this
  omega

end Erdos195
