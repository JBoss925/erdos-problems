module

public import Erdos195.ProductChain
public import Erdos195.ProductDensity
import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace Erdos195

open Filter

private theorem rich_cut {f : ℕ ≃ ℤ} {S : Finset Nat.Primes} {l M q k N : ℕ}
    {K : ℤ} {C : ℝ} (w : CutWindow f S l) (h : w.Rich M C)
    (hM : 0 < M) (hq : q ∣ M) (hb : k+N+K.toNat ≤ l) : FullCut f k q N K := by
  classical
  let : Nonempty (PrimeBox S) := ⟨fun p => ⟨0,p.val.property.pos⟩⟩
  have pos : (0 : ℝ) < Fintype.card (PrimeBox S) := Nat.cast_pos.mpr Fintype.card_pos
  have pick (E : Finset (PrimeBox S)) (v : PrimeBox S → ℤ) (he : richSide E v M C)
      (a : Fin q) : ∃ x ∈ E, (q : ℤ) ∣ v x - a.val := by
    let b : Fin M := ⟨a.val,a.isLt.trans_le (Nat.le_of_dvd hM hq)⟩
    have hp := pos.trans_le (he b)
    have ne : (E.filter fun x => (M : ℤ) ∣ v x - b.val).Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hp
      simp at hp
    obtain ⟨x,hx⟩ := ne
    obtain ⟨hx,div⟩ := Finset.mem_filter.mp hx
    exact ⟨x,hx,(Int.ofNat_dvd.mpr hq).trans div⟩
  choose X hX dX using pick w.E w.v h.2.1
  choose Y hY dY using pick w.F w.u h.2.2
  refine ⟨w.n,w.d,w.hd,(Int.ofNat_dvd.mpr hq).trans h.1,w.u ∘ Y,w.v ∘ X,
    fun a => ⟨dY a,dX a⟩,?_⟩
  intro a b i j hi hj
  obtain ⟨late,early,after,gap⟩ := w.cross _ (hX a) _ (hY b) i j (by omega) (by omega)
  exact ⟨lt_of_le_of_lt (by omega : N ≤ l) late,early,after,
    lt_of_le_of_lt (add_le_add_right (by omega : K ≤ (l : ℤ)) _) gap⟩

/-- Admissible moduli support all demands. At each admissible modulus,
the larger primes that fail to extend it have summable reciprocals. -/
theorem extendible_moduli {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ R : ℕ → Prop, R 1 ∧ ∀ M : ℕ, 0 < M → R M →
      (∀ q : ℕ, q ∣ M → ∀ k N K, FullCut f k q N K) ∧
      Summable (fun p : {p : Nat.Primes // M < p.val ∧ ¬ R (M*p.val)} =>
        1/(p.val : ℝ)) := by
  classical
  obtain ⟨C,hC,windows⟩ := cut_windows hno
  let I := Finset Nat.Primes × ℕ
  choose w base using fun i : I => windows i.1 i.2
  let U := Ultrafilter.of (atTop : Filter I)
  have above (j : I) : ∀ᶠ i in (U : Filter I), j ≤ i :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  let R (M : ℕ) := ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in (U : Filter I), (w i).Rich M D
  refine ⟨R,⟨C,hC,Eventually.of_forall fun i => ?_⟩,?_⟩
  · exact ⟨by simp,fun a => by simpa using (base i).1,fun a => by simpa using (base i).2⟩
  intro M hM h
  obtain ⟨D,hD,rich⟩ := h
  constructor
  · intro q hq k N K
    obtain ⟨i,hi,big⟩ := (rich.and (above (∅,k+N+K.toNat))).exists
    exact rich_cut (w i) hi hM hq big.2
  let B := {p : Nat.Primes // M < p.val ∧ ¬ R (M*p.val)}
  apply summable_of_sum_le (c := M*(8*D)) (fun _ => by dsimp; positivity)
  intro S
  let emb : B ↪ Nat.Primes := ⟨Subtype.val,Subtype.val_injective⟩
  let ok (p : B) (i : I) := (w i).Rich (M*p.val.val) (D*(2*p.val.val))
  have miss : ∀ᶠ i in (U : Filter I), ∀ p ∈ S, ¬ ok p i := by
    apply (eventually_all_finset S).mpr
    intro p _
    have dich : ∀ᶠ i in (U : Filter I), ok p i ∨ ¬ ok p i :=
      Eventually.of_forall (fun i => Classical.em _)
    apply (Ultrafilter.eventually_or.mp dich).resolve_left
    intro yes
    have hp := p.val.property.pos
    exact p.property.2 ⟨D*(2*p.val.val),by positivity,yes⟩
  obtain ⟨i,hi,hbig,hr⟩ := (miss.and ((above (S.map emb,0)).and rich)).exists
  obtain ⟨loss,nn,bound,good⟩ := (w i).extend_budget hM hD hr
  have sub : S.map emb ⊆ i.1 := hbig.1
  let e : ↥S → ↥i.1 := fun p => ⟨p.val.val,sub (Finset.mem_map.mpr ⟨p.val,p.property,rfl⟩)⟩
  have inj : Function.Injective e :=
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥i.1 => z.val) h))
  rw [← Finset.sum_attach]
  calc
    _ ≤ ∑ p : ↥S, loss (e p) := Finset.sum_le_sum fun p _ =>
      le_of_not_gt (fun h => hi p.val p.property (good (e p) p.val.property.1 h))
    _ = ∑ p ∈ Finset.univ.image e, loss p := (Finset.sum_image inj.injOn).symm
    _ ≤ ∑ p, loss p := Finset.sum_le_univ_sum_of_nonneg nn
    _ ≤ _ := bound

/-- Every residue of the entire product shares one cut and stride. -/
theorem product_cuts {f : ℕ ≃ ℤ} (hno : ¬ HasMonotoneAP f 4) :
    ∃ P : Set Nat.Primes, P.Infinite ∧ ∀ S : Finset Nat.Primes, ↑S ⊆ P →
      ∀ k N K, FullCut f k (∏ p ∈ S, p.val) N K := by
  classical
  obtain ⟨R,one,step⟩ := extendible_moduli hno
  have grow (M : ℕ) (hM : 0 < M) (h : R M) (B : ℕ) :
      ∃ p : Nat.Primes, B < p.val ∧ R (M*p.val) := by
    let A := {p : Nat.Primes | M < p.val ∧ ¬ R (M*p.val)}
    have inf : (Aᶜ : Set Nat.Primes).Infinite := by
      intro fin
      have := fin.fintype
      exact Nat.Primes.not_summable_one_div ((summable_subtype_and_compl (s := A)).mp
        ⟨(step M hM h).2, (hasSum_fintype _).summable⟩)
    obtain ⟨_,⟨p,hp,rfl⟩,gt⟩ := (inf.image (f := Subtype.val)
      Subtype.val_injective.injOn).exists_gt (max M B)
    exact ⟨p,(max_lt_iff.mp gt).2,by
      by_contra hn
      exact hp ⟨(max_lt_iff.mp gt).1,hn⟩⟩
  obtain ⟨P,inf,good⟩ := product_chain R one grow
  refine ⟨P,inf,?_⟩
  intro S hs
  obtain ⟨M,hM,h,div⟩ := good S hs
  exact (step M hM h).1 _ div

end Erdos195
