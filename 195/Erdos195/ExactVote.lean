module

public import Erdos195.ShellVote

@[expose] public section
namespace Erdos195

/-- A signed progression, including its starting point. -/
def VotesAP (f : ℕ ≃ ℤ) (a d : ℤ) : Prop :=
  f.symm a < f.symm (a+d) ∧ f.symm (a+d) < f.symm (a+2*d) ∧
    f.symm (a+2*d) < f.symm (a+3*d)

/-- It suffices to separate exact occurrences. A step size may be bad
in every voter if their witnesses have different anchors. -/
theorem exact_vote_fusion {n k : ℕ} (size : 3*k+2 ≤ n) (F : Fin n → (ℕ ≃ ℤ))
    (agree : ∀ x y : ℤ, x ≠ y → consensusBefore F k x y ∨ consensusBefore F k y x)
    (sep : ∀ a d i j, VotesAP (F i) a d → VotesAP (F j) a d → i = j) :
    ∃ g : ℕ ≃ ℤ, ¬ HasMonotoneAP g 4 := by
  obtain ⟨g,iso⟩ := consensus_listing size F agree
  refine ⟨g,fun h => ?_⟩
  obtain ⟨a,d,_,p,q,r⟩ := (hasMonotoneAP_four_iff g).mp h
  obtain ⟨i,j,ne,u,v⟩ := consensus_three size ((iso _ _).mp p)
    ((iso _ _).mp q) ((iso _ _).mp r)
  exact ne (sep a d i j u v)

/-- Only positive tail comparisons matter. Each voter can have its own
translation and an arbitrary initial region. -/
def ShellTail (f : ℕ ≃ ℤ) : Prop :=
  ∃ g : ℕ ≃ ℤ, Nonempty (ShellModel g) ∧ ∃ t A : ℤ, ∀ u v : ℤ, A ≤ u → A ≤ v →
    (f.symm u < f.symm v ↔ g.symm (t+u) < g.symm (t+v))

private theorem compare_bit {g : ℕ ≃ ℤ} (s : ShellModel g) {a b : ℤ}
    (p : a%2 ≠ b%2) (h : g.symm a < g.symm b) :
    s.m a ≤ s.m b ∧ (s.m a = s.m b → a%2 = s.pref (s.m a) 0) := by
  have t := s.order 0 a (b-a) (b-a) (by omega) (by simp)
  rw [show a+(b-a) = b by omega] at t
  refine ⟨(t h).1,fun e => ?_⟩
  have eq := (t h).2 e
  unfold centeredDigit at eq
  norm_num at eq
  omega

/-- A bracket fixes the preference throughout the next band. -/
theorem bracket_band {g : ℕ ≃ ℤ} (s : ShellModel g) {x y z w : ℤ}
    (pos : 1 ≤ y) (ne : y%2 ≠ x%2)
    (l : g.symm y < g.symm x) (r : g.symm x < g.symm (y+2))
    (lo : y+2 ≤ z) (mid : z < w) (hi : w ≤ 4*y)
    (pz : z%2 ≠ y%2) (pw : w%2 = y%2) :
    g.symm y < g.symm z ∧ g.symm z < g.symm w := by
  obtain ⟨u,a⟩ := compare_bit s ne l
  obtain ⟨v,b⟩ := compare_bit s (by omega) r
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
  have low := s.lo (y+2) (by omega)
  rw [abs_of_pos (by omega : 0 < y+2)] at low
  have up := s.up y
  rw [abs_of_pos pos] at up
  have grow := s.grow (s.m y+1)
  have band (q : ℤ) (h : y+2 ≤ q) (e : q ≤ 4*y) : s.m q = s.m y+1 := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with lt|gt
    · have t := s.up q
      rw [abs_of_pos (by omega : 0 < q)] at t
      have := mono (show s.m q+1 ≤ s.m (y+2) by omega)
      omega
    · have t := s.lo q (by omega)
      rw [abs_of_pos (by omega : 0 < q)] at t
      have := mono (show s.m y+1+1 ≤ s.m q by omega)
      omega
  have endm := band (y+2) le_rfl (by omega)
  have zm := band z lo (by omega)
  have wm := band w (by omega) hi
  have pref : s.pref (s.m y+1) 0 ≠ y%2 := by
    by_cases eq : s.m y = s.m x
    · rw [s.flip,← a eq]
      omega
    · have e := b (by omega)
      rw [show s.m x = s.m y+1 by omega] at e
      omega
  constructor
  · by_contra! h
    have := (compare_bit s pz (lt_of_le_of_ne h (g.symm.injective.ne (by omega)))).1
    omega
  · by_contra! h
    have e := (compare_bit s (by omega) (lt_of_le_of_ne h (g.symm.injective.ne (by omega)))).2
      (show s.m w = s.m z by omega)
    rw [wm] at e
    omega

/-- The same anchor and step work independently of the translation. -/
theorem tail_bracket_ap {f : ℕ ≃ ℤ} (shell : ShellTail f) :
    ∃ B : ℤ, ∀ x y : ℤ, B ≤ x → B ≤ y → y%2 ≠ x%2 →
      f.symm y < f.symm x → f.symm x < f.symm (y+2) →
      VotesAP f (1-y%2) (y-(1-y%2)) := by
  obtain ⟨g,⟨s⟩,t,A,iso⟩ := shell
  obtain ⟨R,far⟩ := escape_prefix f (max (f.symm 0) (f.symm 1))
  refine ⟨max A (R+3*|t|+5),?_⟩
  intro x y hx hy ne l r
  let a := 1-y%2
  have shape : a = 0 ∨ a = 1 := by unfold a; omega
  have h := le_abs_self t
  have h' := neg_le_abs t
  have p := (iso y x (by omega) (by omega)).mp l
  have q := (iso x (y+2) (by omega) (by omega)).mp r
  rw [← add_assoc] at q
  obtain ⟨u,v⟩ := bracket_band (z := t+(2*y-a)) (w := t+(3*y-2*a)) s
    (by omega) (by omega) p q (by omega) (by omega) (by omega)
    (by unfold a; omega) (by omega)
  change VotesAP f a (y-a)
  unfold VotesAP
  rw [show a+(y-a) = y by omega, show a+2*(y-a) = 2*y-a by omega,
    show a+3*(y-a) = 3*y-2*a by omega]
  refine ⟨?_,(iso _ _ (by omega) (by omega)).mpr u,(iso _ _ (by omega) (by omega)).mpr v⟩
  have late := far y (by have := le_abs_self y; omega)
  rcases shape with e|e <;> rw [e] <;> omega

/-- A mixed electorate with s shell tails has at least s−2k votes for
one exact progression, with arbitrarily large positive step. -/
theorem shell_shared_ap {n k : ℕ} (F : Fin n → (ℕ ≃ ℤ)) (g : ℕ ≃ ℤ)
    (vote : ∀ x y : ℤ, g.symm x < g.symm y → consensusBefore F k x y)
    (S : Finset (Fin n)) (shell : ∀ i ∈ S, ShellTail (F i)) (A : ℤ) :
    ∃ a d : ℤ, (a = 0 ∨ a = 1) ∧ A < d ∧ 0 < d ∧
      ∃ T : Finset (Fin n), S.card-2*k ≤ T.card ∧ ∀ i ∈ T, VotesAP (F i) a d := by
  classical
  choose! B h using fun i hi => tail_bracket_ap (shell i hi)
  let b := fun i => (B i).natAbs
  obtain ⟨x,y,hx,hy,ne,l,r⟩ := distant_bracket g (max (A+2) (((S.sup b : ℕ) : ℤ)+2))
  let U := dissenters F y x ∪ dissenters F x (y+2)
  refine ⟨1-y%2,y-(1-y%2),by omega,by omega,by omega,S \ U,?_,?_⟩
  · have p := vote _ _ l
    have q := vote _ _ r
    unfold consensusBefore at p q
    have bound : U.card ≤ 2*k := (Finset.card_union_le _ _).trans (by omega)
    have := Finset.le_card_sdiff U S
    omega
  · intro i hi
    have mem := (Finset.mem_sdiff.mp hi).1
    have le : (B i).natAbs ≤ S.sup b := Finset.le_sup (f := b) mem
    simp [U,dissenters] at hi
    exact h i mem x y (by omega) (by omega) ne hi.2.1 hi.2.2

/-- Even without complementarity, enough shell tails force the vote
itself to contain a monotone progression. -/
theorem shell_majority_ap {n k : ℕ} (F : Fin n → (ℕ ≃ ℤ)) (g : ℕ ≃ ℤ)
    (vote : ∀ x y : ℤ, g.symm x < g.symm y → consensusBefore F k x y)
    (S : Finset (Fin n)) (shell : ∀ i ∈ S, ShellTail (F i)) (many : 3*k < S.card) :
    HasMonotoneAP g 4 := by
  obtain ⟨a,d,_,_,pos,T,count,ap⟩ := shell_shared_ap F g vote S shell 0
  have lift (x y : ℤ) (ne : x ≠ y) (h : ∀ i ∈ T, (F i).symm x < (F i).symm y) :
      g.symm x < g.symm y := by
    by_contra! rev
    have sub : T ⊆ dissenters F y x := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,(h i hi).le⟩
    have b := (Finset.card_le_card sub).trans
      (vote _ _ (lt_of_le_of_ne rev (g.symm.injective.ne ne.symm)))
    omega
  exact (hasMonotoneAP_four_iff g).mpr ⟨a,d,pos.ne',lift _ _ (by omega) (fun i hi => (ap i hi).1),
    lift _ _ (by omega) (fun i hi => (ap i hi).2.1),lift _ _ (by omega) (fun i hi => (ap i hi).2.2)⟩

end Erdos195
