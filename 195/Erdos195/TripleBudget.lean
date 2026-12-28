module

public import Erdos195.Fusion
public import Erdos195.ThinRay
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Nat

@[expose] public section
namespace Erdos195

private def CleanSegment (D : ℕ → ℕ) (u v : ℕ)
    (p : ∀ x : ℤ, Fin (D x.natAbs + 1)) : Prop :=
  (∀ x y : ℤ, x ∈ Set.Icc (u : ℤ) v → y ∈ Set.Icc (u : ℤ) v →
     (p x).val = (p y).val → x = y) ∧
  ∀ a b c : ℤ, a ∈ Set.Icc (u : ℤ) v → b ∈ Set.Icc (u : ℤ) v →
    c ∈ Set.Icc (u : ℤ) v → a+c = 2*b →
    (p a).val < (p b).val → (p b).val < (p c).val → False

private theorem clean_segment_closed (D : ℕ → ℕ) (u v : ℕ) :
    IsClosed {p | CleanSegment D u v p} := by
  let F := fun x : ℤ => Fin (D x.natAbs+1)
  let X := ∀ x, F x
  have ev (x : ℤ) : Continuous (fun p : X => p x) := continuous_apply x
  simp only [CleanSegment, Set.ofPred_and]
  apply IsClosed.inter
  · iterate 2
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro
    rename_i x y
    exact (isClosed_discrete {t : F x × F y | x ∈ Set.Icc (u : ℤ) v →
      y ∈ Set.Icc (u : ℤ) v → t.1.val = t.2.val → x = y}).preimage ((ev x).prodMk (ev y))
  · iterate 3
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro
    rename_i a b c
    exact (isClosed_discrete {t : F a × F b × F c | a ∈ Set.Icc (u : ℤ) v →
      b ∈ Set.Icc (u : ℤ) v → c ∈ Set.Icc (u : ℤ) v → a+c = 2*b →
      t.1.val < t.2.1.val → t.2.1.val < t.2.2.val → False}).preimage
        ((ev a).prodMk ((ev b).prodMk (ev c)))

private theorem segment_bound (D : ℕ → ℕ) (u : ℕ) :
    ∃ v ≥ u, ∀ p, ¬ CleanSegment D u v p := by
  by_contra! good
  let S := fun v : ℕ => {p | CleanSegment D u v p}
  have mono : Antitone S := by
    intro i j ij p hp
    have sub : Set.Icc (u : ℤ) i ⊆ Set.Icc (u : ℤ) j :=
      fun _ h => ⟨h.1,h.2.trans (by omega)⟩
    exact ⟨fun x y hx hy => hp.1 x y (sub hx) (sub hy),
      fun a b c ha hb hc => hp.2 a b c (sub ha) (sub hb) (sub hc)⟩
  have nonempty (v : ℕ) : (S v).Nonempty := by
    obtain ⟨p,h⟩ := good (max u v) (le_max_left _ _)
    exact ⟨p,mono (le_max_right u v) h⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun i j => ⟨max i j, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
    nonempty (fun v => (clean_segment_closed D u v).isCompact) (clean_segment_closed D u)
  have ok (v : ℕ) : CleanSegment D u v p := Set.mem_iInter.mp hp v
  let r := fun x => (p x).val
  have inj : Set.InjOn r (Set.Ici (u : ℤ)) := by
    intro x hx y hy
    exact (ok (x.natAbs+y.natAbs)).1 _ _ ⟨hx,by omega⟩ ⟨hy,by omega⟩
  have ord : ThreeAPFreeOrderOn (Set.Ici (u : ℤ)) (fun x y => r x < r y) := by
    refine ⟨fun _ _ => lt_irrefl _,fun _ _ _ _ _ _ => lt_trans,?_,?_⟩
    · intro x hx y hy
      rcases lt_trichotomy (r x) (r y) with l|e|g
      · exact .inr (.inl l)
      · exact .inl (inj hx hy e)
      · exact .inr (.inr g)
    · intro a d _ ha hb hc h
      exact (ok (a.natAbs+2*d.natAbs)).2 _ _ _ ⟨ha,by omega⟩ ⟨hb,by omega⟩
        ⟨hc,by omega⟩ (by omega) h.1 h.2
  have fin (x : ℤ) : {z : ℤ | (u : ℤ) ≤ z ∧ r z < r x}.Finite :=
    Set.Finite.of_injOn (f := r) (fun _ h => h.2) (inj.mono (fun _ h => h.1))
      (Set.finite_Iio (r x))
  have := threeAPFree_ray_finite_pred_unique ord (K := u) (fun _ h => h)
    le_rfl (by omega : (u : ℤ) ≤ u+1) (fin _) (fin _)
  omega

/-- A monotone triple inside a translated interval, in either direction. -/
def RankedTriple (f : ℕ ≃ ℤ) (t : ℤ) (l r : ℕ) : Prop :=
  ∃ a b c : ℤ, a ∈ Set.Icc (l : ℤ) r ∧ b ∈ Set.Icc (l : ℤ) r ∧ c ∈ Set.Icc (l : ℤ) r ∧
    a+c = 2*b ∧ f.symm (t+a) < f.symm (t+b) ∧ f.symm (t+b) < f.symm (t+c)

/-- One fixed sequence of disjoint intervals works simultaneously for every listing
admitting the budget. Only the translation of the window may vary. -/
theorem budget_disjoint_triples (D : ℕ → ℕ) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ k R : ℕ, u k ≤ R → ∀ f : ℕ ≃ ℤ, LocalBudget f D R →
      ∃ t : ℤ, ∀ i < k, RankedTriple f t (u i) (u (i+1)-1) := by
  choose H hle hno using segment_bound D
  let u (i : ℕ) := (fun r => H r + 1)^[i] 0
  have step (i : ℕ) : u (i+1) = H (u i)+1 := Function.iterate_succ_apply' _ _ _
  have sm : StrictMono u :=
    strictMono_nat_of_lt_succ (fun i => by rw [step]; exact Nat.lt_succ_of_le (hle _))
  refine ⟨u,sm,?_⟩
  rintro k R le f ⟨t,p,iso⟩
  refine ⟨t,?_⟩
  intro i ik
  have bound := (sm.monotone (show i+1 ≤ k from ik)).trans le
  rw [step] at bound ⊢
  simp only [Nat.add_sub_cancel]
  have fit (x : ℤ) (hx : x ∈ Set.Icc (u i : ℤ) (H (u i))) : x.natAbs ≤ R := by
    rcases hx with ⟨l,r⟩
    omega
  by_contra miss
  apply hno (u i) p
  constructor
  · intro x y hx hy eq
    apply add_left_cancel (a := t)
    apply f.symm.injective
    exact le_antisymm (le_of_not_gt fun h => eq.not_gt ((iso _ _ (fit y hy) (fit x hx)).mpr h))
      (le_of_not_gt fun h => eq.not_lt ((iso _ _ (fit x hx) (fit y hy)).mpr h))
  · intro a b c ha hb hc e l r
    exact miss ⟨a,b,c,ha,hb,hc,e,(iso a b (fit a ha) (fit b hb)).mp l,
      (iso b c (fit b hb) (fit c hc)).mp r⟩

/-- In every translate, at most K markers suffice to hit the spans of all monotone
triples. The markers need not themselves be terms of the triples. -/
def FewTripleCuts (f : ℕ ≃ ℤ) (R K : ℕ) : Prop :=
  ∀ t : ℤ, ∃ E : Finset ℕ, E.card ≤ K ∧ ∀ a b : ℕ, b ≤ R → RankedTriple f t a b →
    ∃ x ∈ E, a ≤ x ∧ x ≤ b

theorem budget_many_triple_cuts (D : ℕ → ℕ) (K : ℕ) :
    ∃ R, ∀ f, LocalBudget f D R → ¬ FewTripleCuts f R K := by
  classical
  obtain ⟨u,sm,disj⟩ := budget_disjoint_triples D
  refine ⟨u (K+1),?_⟩
  intro f fit few
  obtain ⟨t,trip⟩ := disj (K+1) _ le_rfl f fit
  obtain ⟨E,small,hit⟩ := few t
  choose! x mem lo hi using fun i (h : i<K+1) =>
    hit _ _ ((Nat.sub_le _ 1).trans (sm.monotone (show i+1 ≤ K+1 from h))) (trip i h)
  have ord (i j : ℕ) (l : i<j) (jK : j<K+1) : x i < x j := by
    have a := hi i (l.trans jK)
    have b := lo j jK
    have g : u (i+1) ≤ u j := sm.monotone l
    have h := sm (Nat.lt_succ_self i)
    exact lt_of_le_of_lt a ((Nat.sub_lt (Nat.zero_lt_of_lt h) (by decide)).trans_le (g.trans b))
  have count := Finset.card_le_card_of_injOn (s := Finset.range (K+1)) (t := E) x
    (fun i hi => mem i (Finset.mem_range.mp hi))
    (by
      intro i hi j hj eq
      rcases lt_trichotomy i j with l|l|l
      · exact False.elim ((ord _ _ l (Finset.mem_range.mp hj)).ne eq)
      · exact l
      · exact False.elim ((ord _ _ l (Finset.mem_range.mp hi)).ne eq.symm))
  rw [Finset.card_range] at count
  omega

/-- A disjoint bad-length family cannot meet the fusion threshold if each member
without a short bad length admits uniformly bounded triple cuts. -/
theorem triple_cut_family_limit (D : ℕ → ℕ) (K : ℕ) :
    ∃ R : ℕ, ∀ F : ℕ → (ℕ ≃ ℤ),
      (∀ L i j, BadLength (F i) L → BadLength (F j) L → i = j) →
      ∀ I : Finset ℕ, (∀ i ∈ I, LocalBudget (F i) D R ∧
        ((∀ L ∈ Finset.Icc 1 (2*R/3), ¬ BadLength (F i) L) → FewTripleCuts (F i) R K)) →
        I.card ≤ 2*R/3 := by
  classical
  obtain ⟨R,force⟩ := budget_many_triple_cuts D K
  refine ⟨R,?_⟩
  intro F disj I ok
  have badLen (i : ℕ) (hi : i ∈ I) : ∃ L ∈ Finset.Icc 1 (2*R/3), BadLength (F i) L := by
    by_contra! h
    exact force _ (ok i hi).1 ((ok i hi).2 h)
  choose! L mem bad using badLen
  have bound := Finset.card_le_card_of_injOn (s := I) (t := Finset.Icc 1 (2*R/3)) L
    (fun i hi => mem i hi) (fun i hi j hj eq => disj _ i j (bad i hi) (eq.symm ▸ bad j hj))
  simpa using bound

end Erdos195
