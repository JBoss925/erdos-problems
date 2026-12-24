module

public import Erdos195.ColoredCuts
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos195

/-- One cut and one positive stride work across every class modulo p.
All outer terms precede all inner terms, including across different classes. -/
def FullCut (f : ℕ ≃ ℤ) (k p N : ℕ) (K : ℤ) : Prop :=
  ∃ n : ℕ, ∃ d : ℤ, 0 < d ∧ (p : ℤ) ∣ d ∧ ∃ u v : Fin p → ℤ,
    (∀ a, (p : ℤ) ∣ u a-a.val ∧ (p : ℤ) ∣ v a-a.val) ∧
    ∀ a b : Fin p, ∀ i j : ℕ, i < k → j < k →
      N < f.symm (v a+j*d) ∧ f.symm (v a+j*d) ≤ n ∧ n < f.symm (u b+i*d) ∧
        4*|u b+i*d|+K < |v a+j*d|

/-- Realize every tuple of residues by one offset below a common modulus. -/
private theorem residue_box {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (hm : ∀ i, (m i).Prime) (hinj : Function.Injective m) :
    ∃ Q : ℕ, 0 < Q ∧ (∀ i, (m i : ℤ) ∣ (Q : ℤ)) ∧
      ∃ box : (∀ i, Fin (m i)) → Fin Q,
        ∀ x i, (m i : ℤ) ∣ ((box x).val : ℤ) - (x i).val := by
  classical
  let Q := ∏ i, m i
  have hQ : 0 < Q := Finset.prod_pos (fun i _ => (hm i).pos)
  have hd (i : ι) : m i ∣ Q := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have pp : (↑(Finset.univ : Finset ι) : Set ι).Pairwise (Function.onFun Nat.Coprime m) :=
    fun i _ j _ h => (Nat.coprime_primes (hm i) (hm j)).mpr (hinj.ne h)
  let crt (x : ∀ i, Fin (m i)) := Nat.chineseRemainderOfFinset
    (fun i => (x i).val) m Finset.univ (fun i _ => (hm i).ne_zero) pp
  refine ⟨Q,hQ,fun i => by exact_mod_cast hd i,
    fun x => ⟨(crt x).val % Q,Nat.mod_lt _ hQ⟩,?_⟩
  intro x i
  apply Nat.modEq_iff_dvd.mp
  change (x i).val % m i = (crt x).val % Q % m i
  rw [Nat.mod_mod_of_dvd _ (hd i)]
  exact ((crt x).property i (Finset.mem_univ i)).symm

/-- Any finite family of distinct primes with sufficiently large reciprocal
sum contains a modulus admitting the full synchronization. -/
theorem prime_cut_selection (k : ℕ) (hk : 0 < k) :
    ∃ H : ℝ, ∀ {f : ℕ ≃ ℤ}, ¬ HasMonotoneAP f 4 →
      ∀ (N : ℕ) (K : ℤ) (S : Finset Nat.Primes),
        H < ∑ p ∈ S, 1/(p : ℝ) → ∃ p ∈ S, FullCut f k p N K := by
  classical
  obtain ⟨C,hC,localCuts⟩ := colored_cuts k hk
  refine ⟨4*C,?_⟩
  intro f hno N K S mass
  let m (i : S) := i.val.val
  have hm (i : S) : (m i).Prime := i.val.property
  obtain ⟨Q,hQ,hd,box,hbox⟩ := residue_box m hm
    (fun _ _ h => Subtype.ext (Subtype.ext h))
  obtain ⟨color,cut,d,u,v,terms,cross⟩ := localCuts hno Q hQ N K
  have hmass : 4*(C : ℝ) < ∑ i : S, 1/(m i : ℝ) := by
    rw [← Finset.sum_attach S] at mass
    exact mass
  obtain ⟨p,c,t,cover⟩ := shared_projection m (fun i => (hm i).pos) hC hmass
    (color ∘ box) (cut ∘ box)
  choose X hX using fun a => (cover a).1
  choose Y hY using fun a => (cover a).2
  let lo (a : Fin (m p)) := box (X a)
  let hi (a : Fin (m p)) := box (Y a)
  have same (a b : Fin (m p)) : color (lo a) = color (hi b) :=
    (hX a).1.trans (hY b).1.symm
  let z : Fin (m p) := ⟨0,(hm p).pos⟩
  let D := d (lo z)
  have ehi (b : Fin (m p)) : D = d (hi b) := (cross _ _ (same z b)).1
  have elo (a : Fin (m p)) : D = d (lo a) :=
    (ehi z).trans (cross _ _ (same a z)).1.symm
  refine ⟨p.val,p.property,t,D,(terms _).1,(hd p).trans (terms _).2.1,
    fun b => u (hi b),fun a => v (lo a),?_,?_⟩
  · intro a
    have h₁ := hbox (Y a) p
    have h₂ := hbox (X a) p
    rw [(hY a).2.1] at h₁
    rw [(hX a).2.1] at h₂
    exact ⟨by simpa [hi] using dvd_add ((hd p).trans (terms (hi a)).2.2.1) h₁,
      by simpa [lo] using dvd_add ((hd p).trans (terms (lo a)).2.2.2) h₂⟩
  intro a b i j h₁ h₂
  obtain ⟨late,early,after,gap⟩ := (cross _ _ (same a b)).2 i j h₁ h₂
  rw [← elo a] at late early gap
  rw [← ehi b] at after gap
  exact ⟨late,early.trans (hX a).2.2,lt_of_le_of_lt (hY b).2.2 after,gap⟩

/-- A fixed modulus works for every prefix and additive gap. -/
def GoodPrime (f : ℕ ≃ ℤ) (k : ℕ) (p : Nat.Primes) : Prop :=
  ∀ (N : ℕ) (K : ℤ), FullCut f k p N K

/-- The exceptional primes have finite reciprocal sum. Passing to the
maximum of finitely many failed demands keeps N and K inside GoodPrime. -/
theorem exceptional_primes_summable {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (k : ℕ) (hk : 0 < k) :
    Summable (fun p : {p : Nat.Primes // ¬ GoodPrime f k p} => 1/(p.val : ℝ)) := by
  classical
  obtain ⟨H,select⟩ := prime_cut_selection k hk
  apply summable_of_sum_le (c := H) (fun _ => by dsimp; positivity)
  intro S
  let emb : {p : Nat.Primes // ¬ GoodPrime f k p} ↪ Nat.Primes :=
    ⟨Subtype.val,Subtype.val_injective⟩
  have fail (p : {p : Nat.Primes // ¬ GoodPrime f k p}) :
      ∃ N K, ¬ FullCut f k p.val N K := by
    have h := p.property
    unfold GoodPrime at h
    push Not at h
    exact h
  choose N K bad using fail
  by_contra! h
  have mass : H < ∑ p ∈ S.map emb, 1/(p : ℝ) := by
    rw [Finset.sum_map]
    exact h
  obtain ⟨p,hp,cut⟩ := select hno (S.sup N) (S.sup (fun i => (K i).toNat) : ℕ) _ mass
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
  apply bad i
  obtain ⟨n,d,hd,div,u,v,res,sep⟩ := cut
  refine ⟨n,d,hd,div,u,v,res,?_⟩
  intro a b j l hj hl
  have hn := Finset.le_sup (f := N) hi
  have hm := Finset.le_sup (f := fun i => (K i).toNat) hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sep a b j l hj hl
  exact ⟨hn.trans_lt h₁,h₂,h₃,by omega⟩

/-- In particular, for each prescribed length the good primes have divergent
reciprocal sum. -/
theorem good_primes_not_summable {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (k : ℕ) (hk : 0 < k) :
    ¬ Summable (fun p : {p : Nat.Primes // GoodPrime f k p} => 1/(p.val : ℝ)) := by
  intro h
  apply Nat.Primes.not_summable_one_div
  exact (summable_subtype_and_compl (s := {p | GoodPrime f k p})).mp
    ⟨h,exceptional_primes_summable hno k hk⟩

theorem infinitely_many_good_primes {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4)
    (k : ℕ) (hk : 0 < k) : Set.Infinite {p : Nat.Primes | GoodPrime f k p} := by
  intro h
  let : Fintype {p : Nat.Primes // GoodPrime f k p} := h.fintype
  exact good_primes_not_summable hno k hk (hasSum_fintype _).summable

end Erdos195
