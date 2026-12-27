module

public import Erdos195.InfiniteCut
public import Erdos195.ThinRay

@[expose] public section
namespace Erdos195

/-- The affine embedding misses zero but contains every power of four. -/
def lift3 (x : ℤ) := 1+3*x

private theorem lift3_inj : Function.Injective lift3 := by
  intro x y
  unfold lift3
  omega

def spine (n : ℕ) : ℤ := (4^n-1)/3

private theorem lift_spine (n : ℕ) : lift3 (spine n) = 4^n := by
  have h := Int.modEq_iff_dvd.mp (Int.ModEq.pow n (show (1 : ℤ) ≡ 4 [ZMOD 3] by decide))
  rw [one_pow] at h
  unfold lift3 spine
  omega

private theorem spine_inf : (Set.range spine).Infinite := by
  apply Set.infinite_range_of_injective
  intro m n e
  have h := congrArg lift3 e
  rw [lift_spine,lift_spine] at h
  exact (pow_right_strictMono₀ (show (1 : ℤ) < 4 by decide)).injective h

/-- The same infinite set occurs at every stage, together with a growing interval. -/
def cutStage (n : ℕ) : Set ℤ := Set.range spine ∪ Set.Icc (-(n : ℤ)) n

private theorem stage_inf (n : ℕ) : (cutStage n).Infinite :=
  spine_inf.mono Set.subset_union_left

private theorem stage_thin (n k : ℕ) :
    {x ∈ lift3 '' cutStage n | ¬ (2 : ℤ)^k ∣ x}.Finite := by
  apply (((Set.finite_Iio k).image (fun i : ℕ => (4 : ℤ)^i)).union
    ((Set.finite_Icc (-(n : ℤ)) (n : ℤ)).image lift3)).subset
  rintro x ⟨⟨y,h,rfl⟩,bad⟩
  rcases h with ⟨m,rfl⟩|h
  · rw [lift_spine] at bad ⊢
    left
    refine ⟨m,?_,rfl⟩
    change m < k
    apply lt_of_not_ge
    intro le
    apply bad
    rw [show (4 : ℤ) = 2^2 by decide,← pow_mul]
    exact pow_dvd_pow _ (by omega)
  · exact .inr ⟨_,h,rfl⟩

/-- An avoiding order on the whole of ℤ, with a specified listable part. -/
def stageOrder (n : ℕ) (x y : ℤ) :=
  bitCut (lift3 '' cutStage n) (lift3 x) (lift3 y)

/-- Relative order preserved when more points enter the listable part. -/
def stageLimit (x y : ℤ) := lt2IntColex (lift3 x) (lift3 y)

theorem stage_exact (n : ℕ) :
    StrictZOrder (stageOrder n) ∧ OrderAvoidsFour (stageOrder n) ∧
    (cutStage n).Infinite ∧
    ∀ x : ℤ, {y : ℤ | stageOrder n y x}.Finite ↔ x ∈ cutStage n := by
  have nz : 0 ∉ lift3 '' cutStage n := by
    rintro ⟨y,_,eq⟩
    unfold lift3 at eq
    omega
  obtain ⟨ord,free,fin⟩ := bitCut_exact ((stage_inf n).image lift3_inj.injOn) nz (stage_thin n)
  refine ⟨ord.affine 1 3 (by decide),free.affine 1 3,stage_inf n,?_⟩
  intro x
  constructor
  · intro h
    by_contra out
    have miss : lift3 x ∉ lift3 '' cutStage n := by
      rintro ⟨y,hy,eq⟩
      exact out (lift3_inj eq ▸ hy)
    exact stage_inf n (h.subset fun y hy => Or.inl ⟨⟨y,hy,rfl⟩,miss⟩)
  · intro hx
    exact ((fin (lift3 x)).mpr ⟨x,hx,rfl⟩).preimage lift3_inj.injOn

theorem stage_agreement {x y : ℤ} {n : ℕ} (hx : x ∈ cutStage n) (hy : y ∈ cutStage n) :
    stageOrder n x y ↔ stageLimit x y := by
  have h : lift3 x ∈ lift3 '' cutStage n := ⟨x,hx,rfl⟩
  have g : lift3 y ∈ lift3 '' cutStage n := ⟨y,hy,rfl⟩
  simp [stageOrder,bitCut,h,g,stageLimit,lt2IntColex]

theorem stage_exhaustion :
    Monotone cutStage ∧ ∀ x : ℤ, ∀ n : ℕ, x.natAbs ≤ n → x ∈ cutStage n := by
  constructor
  · intro i j ij x h
    rcases h with h|⟨l,u⟩
    · exact .inl h
    · exact .inr ⟨by omega,by omega⟩
  · exact fun x n h => .inr ⟨by omega,by omega⟩

theorem stage_limit_three_free : ThreeAPFreeOrderOn Set.univ stageLimit := by
  have ord := lt2IntDual_strict.affine 1 3 (by decide)
  refine ⟨fun x _ => ord.irrefl x,fun x _ y _ z _ h g => ord.trans z y x g h,?_,?_⟩
  · exact fun x _ y _ => (ord.trichot x y).imp id Or.symm
  · intro a d hd _ _ _ chain
    apply lt2IntColex_no_3AP (lift3 a) (3*d) (by omega)
    rw [show lift3 a+3*d = lift3 (a+d) by unfold lift3; omega,
        show lift3 a+2*(3*d) = lift3 (a+2*d) by unfold lift3; omega]
    exact chain

/-- Every point loses finiteness in the limit. In particular the stages
preserve the old comparisons but cannot preserve the old ranks. -/
theorem stage_limit_collapse (x : ℤ) : {z : ℤ | stageLimit z x}.Infinite := by
  let y := 4*x+2
  have earlier : stageLimit y x := by
    apply lt2IntColex_toward_neg_one (by unfold lift3; omega)
    rw [show lift3 y+1 = (lift3 x+1)*4 by unfold lift3 y; omega, pow_succ]
    exact mul_dvd_mul (padicValInt_dvd (p := 2) _) (by decide : (2 : ℤ) ∣ 4)
  exact (threeAPFree_ray_infinite_pred stage_limit_three_free
    (K := min x y) (fun _ _ => trivial) (min_le_right _ _) (min_le_left _ _) earlier).mono
      (fun _ h => h.2)

/-- There is no fixed finite list of possible predecessors even after
discarding any number of stages. A new predecessor persists forever. -/
theorem stage_new_predecessor (x : ℤ) (N : ℕ) (F : Set ℤ) (fin : F.Finite) :
    ∃ y : ℤ, y ∉ F ∧ ∃ m ≥ N, ∀ n ≥ m, x ∈ cutStage n ∧
      y ∈ cutStage n ∧ stageOrder n y x := by
  obtain ⟨y,hy,out⟩ : ∃ y : ℤ, stageLimit y x ∧ y ∉ F := by
    by_contra! h
    exact stage_limit_collapse x (fin.subset fun z hz => h z hz)
  refine ⟨y,out,N+x.natAbs+y.natAbs,by omega,?_⟩
  intro n hn
  have a := stage_exhaustion.2 x n (by omega)
  have b := stage_exhaustion.2 y n (by omega)
  exact ⟨a,b,(stage_agreement b a).mpr hy⟩

end Erdos195
