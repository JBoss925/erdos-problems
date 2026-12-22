module

/-!
# Exact Pre-Aggregated BBMST Certificate Data & Kernel Evaluators for Erdős #273

This module contains pure `Init`-only 2-level chunked data structures, fixed-point `ℕ` BBMST
evaluators, and certified branch-and-bound proof trees (all checked inside Lean's kernel via
`decide` with shallow recursion depth — ZERO `set_option`, ZERO `native_decide`, ZERO `sorry`):
- `p ≤ 947` (92-leaf Parity-Conserved BBMST tree -> `erdos273_max_prime_gt_947`)
- Infinite `7`-smooth `{2, 3, 5, 7}` (53-leaf tree + infinite tail -> `no_erdos273_seven_smooth`)
- Universal `{2, 3, 5, r₃ ≥ 29}` + `{2, 3, 5, r}` (`r ∈ {11, 13, 17, 19, 23}`) + composite witness
  tables (`comp23`, `comp237`) -> `omega_lcm_ge_five`.
-/

@[expose] public section

namespace Erdos273
namespace BBMSTData

/-- Fixed-point scaling factor `10^10` for zero-GCD rational upper bounds in `ℕ`. -/
def scale : Nat := 10000000000

/-- Ceiling division `⌈a / b⌉` in `ℕ`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Structurally recursive Euclidean GCD with fuel (avoids `WellFounded.fix` in kernel). -/
def gcdFuel : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b => if b == 0 then a else gcdFuel fuel b (a % b)

def natLcm (a b : Nat) : Nat :=
  let g := gcdFuel 30 a b
  if g == 0 then 0 else (a / g) * b

/-- Pre-parsed modulus item `q = mp * pe` with `pe = p^a` and `2`-adic valuation `v2`. -/
structure ModItem where
  q : Nat
  mp : Nat
  pe : Nat
  v2 : Nat
  mpp : List Nat
  deriving Repr, DecidableEq

/-- Pre-aggregation bucket key: `(prime support list, min v2 2)`. -/
abbrev BucketKey := List Nat × Nat

/-- Pre-aggregated BBMST stage data for prime `p`, with unbranched items chunked in groups of ≤ 6. -/
structure StageData where
  p : Nat
  branched : List ModItem
  unbranchedChunks : List (List ModItem)
  m1U : List (BucketKey × Nat)
  m2UU : List (BucketKey × Nat)
  m2BU : List (List (BucketKey × Nat))
  deriving Repr, DecidableEq

/-- Leaf kill mode for Parity-Conserved BBMST. -/
inductive LeafMode where
  | O
  | E
  | Joint
  deriving Repr, DecidableEq

/-- Branch-and-bound certificate tree splitting on `q ∉ Q_O` (`ifNotO`) vs `q ∈ Q_O` (`ifO`). -/
inductive BBTree where
  | leaf (mode : LeafMode) (deltas : List (Nat × Nat))
  | branch (q : Nat) (ifNotO ifO : BBTree)
  deriving Repr, DecidableEq

def addBucket {κ : Type} [BEq κ] (k : κ) (v : Nat) : List (κ × Nat) → List (κ × Nat)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k == k' then (k', v' + v) :: rest else (k', v') :: addBucket k v rest

def mergeTables {κ : Type} [BEq κ] (t₁ t₂ : List (κ × Nat)) : List (κ × Nat) :=
  t₂.foldl (fun acc kv => addBucket kv.1 kv.2 acc) t₁

def mergePrimes (a b : List Nat) : List Nat :=
  a ++ b.filter (fun x => !a.contains x)

def foldPairs {α β : Type} (f : β → α → α → Nat → β) (init : β) : List α → β
  | [] => init
  | x :: xs =>
      let acc1 := f init x x 1
      let acc2 := xs.foldl (fun acc y => f acc x y 2) acc1
      foldPairs f acc2 xs

def mergeTablePairs {κ : Type} [BEq κ] : List (List (κ × Nat)) → List (List (κ × Nat))
  | [] => []
  | [t] => [t]
  | t₁ :: t₂ :: rest => mergeTables t₁ t₂ :: mergeTablePairs rest

def mergeTableListAux {κ : Type} [BEq κ] : Nat → List (List (κ × Nat)) → List (κ × Nat)
  | _, [] => []
  | _, [t] => t
  | 0, t :: ts => ts.foldl mergeTables t
  | fuel + 1, ts => mergeTableListAux fuel (mergeTablePairs ts)

def mergeTableList {κ : Type} [BEq κ] (ts : List (List (κ × Nat))) : List (κ × Nat) :=
  mergeTableListAux 10 ts

def buildM1UChunk (S : Nat) (c : List ModItem) : List (BucketKey × Nat) :=
  c.foldl (fun tbl u => addBucket (u.mpp, min u.v2 2) (ceilDiv S u.q) tbl) []

def buildM1UChunks (S : Nat) (cs : List (List ModItem)) : List (BucketKey × Nat) :=
  cs.foldl (fun tbl c => mergeTables tbl (buildM1UChunk S c)) []

def buildM2CrossChunk (S : Nat) (c₁ c₂ : List ModItem) : List (BucketKey × Nat) :=
  c₁.foldl (fun tbl u₁ =>
    let row := c₂.foldl (fun tbl2 u₂ =>
      let k : BucketKey := (mergePrimes u₁.mpp u₂.mpp, min (max u₁.v2 u₂.v2) 2)
      addBucket k (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp)) tbl2) []
    mergeTables tbl row) []

def buildM2DiagChunk (S : Nat) : List ModItem → List (BucketKey × Nat)
  | [] => []
  | u₁ :: rest =>
      let row := rest.foldl (fun tbl u₂ =>
        let k : BucketKey := (mergePrimes u₁.mpp u₂.mpp, min (max u₁.v2 u₂.v2) 2)
        addBucket k (ceilDiv (2 * S) (u₁.pe * u₂.pe * natLcm u₁.mp u₂.mp)) tbl)
        [((mergePrimes u₁.mpp u₁.mpp, min u₁.v2 2), ceilDiv S (u₁.pe * u₁.pe * u₁.mp))]
      mergeTables row (buildM2DiagChunk S rest)

def buildM2UURows (S : Nat) : List (List ModItem) → List (List (BucketKey × Nat))
  | [] => []
  | c :: cs =>
      let parts := buildM2DiagChunk S c :: cs.map (buildM2CrossChunk S c)
      mergeTableList parts :: buildM2UURows S cs

def buildM2UUChunks (S : Nat) (cs : List (List ModItem)) : List (BucketKey × Nat) :=
  mergeTableList (buildM2UURows S cs)

def buildM2BUChunks (S : Nat) (B : List ModItem) (cs : List (List ModItem)) :
    List (List (BucketKey × Nat)) :=
  B.map (fun b => mergeTableList (cs.map (buildM2CrossChunk S [b])))

def checkStagePreagg (S : Nat) (st : StageData) : Bool :=
  (st.m1U == buildM1UChunks S st.unbranchedChunks) &&
  (st.m2UU == buildM2UUChunks S st.unbranchedChunks) &&
  (st.m2BU == buildM2BUChunks S st.branched st.unbranchedChunks)

def isPowOf (p : Nat) : Nat → Nat → Bool
  | 0, n => n == 1
  | fuel + 1, n => if n == 1 then true else (n % p == 0) && isPowOf p fuel (n / p)

def checkItem (p : Nat) (psTail : List Nat) (it : ModItem) : Bool :=
  (3 ≤ it.q) &&
  (it.mp * it.pe == it.q) &&
  (1 < it.pe) &&
  isPowOf p 25 it.pe &&
  (it.mp % p != 0) &&
  (it.q % (2 ^ it.v2) == 0) &&
  (it.q % (2 ^ (it.v2 + 1)) != 0) &&
  psTail.all (fun r => (it.mp % r != 0) || it.mpp.contains r)

def checkPoolSound : List StageData → Bool
  | [] => true
  | st :: rest =>
      let psTail := rest.map StageData.p
      (st.p > 1) &&
      st.branched.all (checkItem st.p psTail) &&
      st.unbranchedChunks.all (fun c => c.all (checkItem st.p psTail)) &&
      checkPoolSound rest

/-- Lookup distortion numerator for prime `k` with optional base overrides and high-prime default. -/
def lookupList : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (p, n) :: rest, k => if p == k then some n else lookupList rest k

def lookupD (defaultHi : Nat) (base : List (Nat × Nat)) (dlist : List (Nat × Nat)) (k : Nat) : Nat :=
  match lookupList dlist k with
  | some n => n
  | none =>
      match lookupList base k with
      | some n => n
      | none => if 37 ≤ k then defaultHi else 0

def nuND (denom defaultHi : Nat) (base dlist : List (Nat × Nat))
    (skip2 : Bool) (supp : List Nat) : Nat × Nat :=
  supp.foldl (fun (acc : Nat × Nat) r =>
    if skip2 && r == 2 then acc
    else
      let d := lookupD defaultHi base dlist r
      if d == 0 then acc else (acc.1 * denom, acc.2 * (denom - d))) (1, 1)

def sumPairs {α : Type} (f : α → α → Nat → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x x 1 + xs.foldl (fun acc y => acc + f x y 2) 0 + sumPairs f xs

def stageScaledBound (S denom defaultHi : Nat) (base dlist : List (Nat × Nat))
    (fO fE : List Nat) (mode : LeafMode) (st : StageData) : Nat :=
  let p := st.p
  let dp := lookupD defaultHi base dlist p
  let m1_U := st.m1U.foldl (fun acc ((supp, v2c), s) =>
    match mode with
    | .O =>
        let (nn, nd) := nuND denom defaultHi base dlist false supp
        acc + ceilDiv (s * nn) nd
    | .E =>
        let fac := if v2c ≥ 1 then 2 else 1
        let (nn, nd) := nuND denom defaultHi base dlist (v2c == 1) supp
        acc + ceilDiv (fac * s * nn) nd
    | .Joint =>
        let (nn, nd) := nuND denom defaultHi base dlist false supp
        acc + ceilDiv (2 * s * nn) nd) 0
  let m1_B := st.branched.foldl (fun acc b =>
    match mode with
    | .O =>
        if fE.contains b.q then acc
        else
          let (nn, nd) := nuND denom defaultHi base dlist false b.mpp
          acc + ceilDiv (S * nn) (b.q * nd)
    | .E =>
        if fO.contains b.q then acc
        else
          let qeff := if b.v2 ≥ 1 then b.q / 2 else b.q
          let (nn, nd) := nuND denom defaultHi base dlist (b.v2 == 1) b.mpp
          acc + ceilDiv (S * nn) (qeff * nd)
    | .Joint =>
        let c1 := if fE.contains b.q && b.v2 == 0 then 1 else 2
        let (nn, nd) := nuND denom defaultHi base dlist false b.mpp
        acc + ceilDiv (c1 * S * nn) (b.q * nd)) 0
  let m1 := m1_U + m1_B
  if dp == 0 then m1
  else
    let m2_UU := st.m2UU.foldl (fun acc ((supp, mv2c), s) =>
      match mode with
      | .O =>
          let (nn, nd) := nuND denom defaultHi base dlist false supp
          acc + ceilDiv (s * nn) nd
      | .E =>
          let fac := if p == 2 then 4 else if mv2c ≥ 1 then 2 else 1
          let (nn, nd) := nuND denom defaultHi base dlist (mv2c == 1) supp
          acc + ceilDiv (fac * s * nn) nd
      | .Joint =>
          let c2 := if p == 2 then 4 else 2
          let (nn, nd) := nuND denom defaultHi base dlist false supp
          acc + ceilDiv (c2 * s * nn) nd) 0
    let m2_BU := (st.branched.zip st.m2BU).foldl (fun acc (b, tbl) =>
      let sb : Nat := if fO.contains b.q then 1 else if fE.contains b.q then 2 else 0
      let sub := tbl.foldl (fun acc2 ((supp, mv2c), s) =>
        match mode with
        | .O =>
            if sb == 2 then acc2
            else
              let (nn, nd) := nuND denom defaultHi base dlist false supp
              acc2 + ceilDiv (s * nn) nd
        | .E =>
            if sb == 1 then acc2
            else
              let fac := if p == 2 then 4 else if mv2c ≥ 1 then 2 else 1
              let (nn, nd) := nuND denom defaultHi base dlist (mv2c == 1) supp
              acc2 + ceilDiv (fac * s * nn) nd
        | .Joint =>
            let wO := if sb != 2 then 2 else 0
            let wE := if sb != 1 then (if p == 2 then 4 else if mv2c ≥ 1 then 2 else 1) else 0
            let c2 := max wO wE
            if c2 == 0 then acc2
            else
              let (nn, nd) := nuND denom defaultHi base dlist false supp
              acc2 + ceilDiv (c2 * s * nn) nd) 0
      acc + sub) 0
    let m2_BB := sumPairs (fun b₁ b₂ mult =>
      let s₁ : Nat := if fO.contains b₁.q then 1 else if fE.contains b₁.q then 2 else 0
      let s₂ : Nat := if fO.contains b₂.q then 1 else if fE.contains b₂.q then 2 else 0
      let mv2 := max b₁.v2 b₂.v2
      let L := natLcm b₁.mp b₂.mp
      let supp := mergePrimes b₁.mpp b₂.mpp
      match mode with
      | .O =>
          if s₁ == 2 || s₂ == 2 then 0
          else
            let (nn, nd) := nuND denom defaultHi base dlist false supp
            ceilDiv (mult * S * nn) (b₁.pe * b₂.pe * L * nd)
      | .E =>
          if s₁ == 1 || s₂ == 1 then 0
          else
            let fac := if p == 2 then 4 else if mv2 ≥ 1 then 2 else 1
            let (nn, nd) := nuND denom defaultHi base dlist (mv2 == 1) supp
            ceilDiv (mult * fac * S * nn) (b₁.pe * b₂.pe * L * nd)
      | .Joint =>
          let canO := (s₁ != 2) && (s₂ != 2)
          let canE := (s₁ != 1) && (s₂ != 1)
          if !canO && !canE then 0
          else
            let wO := if canO then 2 else 0
            let wE := if canE then (if p == 2 then 4 else if mv2 ≥ 1 then 2 else 1) else 0
            let c2 := max wO wE
            let (nn, nd) := nuND denom defaultHi base dlist false supp
            ceilDiv (mult * c2 * S * nn) (b₁.pe * b₂.pe * L * nd)) st.branched
    let m2 := m2_UU + m2_BU + m2_BB
    let m2_div := ceilDiv (m2 * denom * denom) (4 * dp * (denom - dp))
    min m1 m2_div

def checkLeaf (S denom defaultHi : Nat) (base : List (Nat × Nat))
    (stages : List StageData) (tailScaled : Nat)
    (fO fE : List Nat) (mode : LeafMode) (dlist : List (Nat × Nat)) : Bool :=
  (0 < denom) &&
  (defaultHi < denom) &&
  base.all (fun kv => kv.2 < denom) &&
  dlist.all (fun kv => kv.2 < denom) &&
  (match mode with | .Joint => lookupD defaultHi base dlist 2 == 0 | _ => true) &&
  let total := stages.foldl (fun acc st =>
    acc + stageScaledBound S denom defaultHi base dlist fO fE mode st) 0
  let (nuNum, nuDen) := nuND denom defaultHi base dlist false (stages.map StageData.p)
  match mode with
  | .O => total + ceilDiv (nuNum * tailScaled) nuDen < S
  | .E => total + ceilDiv (2 * nuNum * tailScaled) nuDen < S
  | .Joint => total + ceilDiv (2 * nuNum * tailScaled) nuDen < 3 * S

def checkBBTree (S denom defaultHi : Nat) (base : List (Nat × Nat))
    (stages : List StageData) (tailScaled : Nat)
    (fO fE : List Nat) : BBTree → Bool
  | .leaf mode dlist => checkLeaf S denom defaultHi base stages tailScaled fO fE mode dlist
  | .branch q ifNotO ifO =>
      checkBBTree S denom defaultHi base stages tailScaled fO (q :: fE) ifNotO &&
      checkBBTree S denom defaultHi base stages tailScaled (q :: fO) fE ifO

def inPool (stages : List StageData) (q : Nat) : Bool :=
  stages.any (fun st =>
    st.branched.any (fun it => it.q == q) ||
    st.unbranchedChunks.any (fun c => c.any (fun it => it.q == q)))

def stripPrime (p : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if p > 1 && n % p == 0 then stripPrime p fuel (n / p) else n

def isSmoothBool (ps : List Nat) (n : Nat) : Bool :=
  (0 < n) && (ps.foldl (fun cur p => stripPrime p 25 cur) n == 1)

def checkChunkSorted (prev : Option Nat) : List (Nat × Nat) → Option (Option Nat)
  | [] => some prev
  | (x, _) :: rest =>
      match prev with
      | none => checkChunkSorted (some x) rest
      | some p => if p < x then checkChunkSorted (some x) rest else none

def isChunkedStrictlySorted (cs : List (List (Nat × Nat))) : Bool :=
  let rec go (prev : Option Nat) : List (List (Nat × Nat)) → Bool
    | [] => true
    | c :: rest =>
        match checkChunkSorted prev c with
        | none => false
        | some nxt => go nxt rest
  go none cs

def checkChunkContig (expected : Nat) : List (Nat × Nat) → Option Nat
  | [] => some expected
  | (x, _) :: rest => if x == expected then checkChunkContig (expected + 1) rest else none

def isChunkedContigRange (lo hi : Nat) (cs : List (List (Nat × Nat))) : Bool :=
  let rec go (exp : Nat) : List (List (Nat × Nat)) → Bool
    | [] => exp == hi + 1
    | c :: rest =>
        match checkChunkContig exp c with
        | none => false
        | some nxt => go nxt rest
  go lo cs

def checkSmoothWitnesses (ps : List Nat) (stages : List StageData)
    (ws : List (List (Nat × Nat))) : Bool :=
  isChunkedStrictlySorted ws &&
  ws.all (fun c => c.all (fun (x, d) =>
    isSmoothBool ps x &&
    if d == 0 then (x ≤ 2) || inPool stages x
    else (1 < d) && (d < 2 * x + 1) && ((2 * x + 1) % d == 0)))

def checkCompositesOnly (ps : List Nat) (ws : List (List (Nat × Nat))) : Bool :=
  isChunkedStrictlySorted ws &&
  ws.all (fun c => c.all (fun (x, d) =>
    (3 ≤ x) && isSmoothBool ps x && (1 < d) && (d < 2 * x + 1) && ((2 * x + 1) % d == 0)))

def checkCoverRange (lo hi : Nat) (stages : List StageData)
    (ws : List (List (Nat × Nat))) : Bool :=
  isChunkedContigRange lo hi ws &&
  ws.all (fun c => c.all (fun (q, d) =>
    if d == 0 then inPool stages q
    else (1 < d) && (d < 2 * q + 1) && ((2 * q + 1) % d == 0)))

def lowInvSumChunks (S : Nat) (ws : List (List (Nat × Nat))) : Nat :=
  ws.foldl (fun acc c => acc + c.foldl (fun a kv => a + S / kv.1) 0) 0

/-! ## Certificate 1: World Record `p_max > 947` (92-leaf Parity-BBMST) -/

def stages947 : List StageData := [
  StageData.mk 443 []
   [[ModItem.mk 443 1 443 0 []]]
   [(([], 0), 22573364)]
   [(([], 0), 50956)]
   [],
  StageData.mk 431 []
   [[ModItem.mk 431 1 431 0 []]]
   [(([], 0), 23201857)]
   [(([], 0), 53833)]
   [],
  StageData.mk 419 []
   [[ModItem.mk 419 1 419 0 []]]
   [(([], 0), 23866349)]
   [(([], 0), 56961)]
   [],
  StageData.mk 359 []
   [[ModItem.mk 359 1 359 0 []]]
   [(([], 0), 27855154)]
   [(([], 0), 77591)]
   [],
  StageData.mk 293 []
   [[ModItem.mk 293 1 293 0 []]]
   [(([], 0), 34129693)]
   [(([], 0), 116484)]
   [],
  StageData.mk 281 []
   [[ModItem.mk 281 1 281 0 []]]
   [(([], 0), 35587189)]
   [(([], 0), 126645)]
   [],
  StageData.mk 251 []
   [[ModItem.mk 251 1 251 0 []]]
   [(([], 0), 39840638)]
   [(([], 0), 158728)]
   [],
  StageData.mk 239 []
   [[ModItem.mk 239 1 239 0 []]]
   [(([], 0), 41841005)]
   [(([], 0), 175067)]
   [],
  StageData.mk 233 []
   [[ModItem.mk 233 1 233 0 []]]
   [(([], 0), 42918455)]
   [(([], 0), 184200)]
   [],
  StageData.mk 199 []
   [[ModItem.mk 398 2 199 1 [2]]]
   [(([2], 1), 25125629)]
   [(([2], 1), 126260)]
   [],
  StageData.mk 193 []
   [[ModItem.mk 386 2 193 1 [2]]]
   [(([2], 1), 25906736)]
   [(([2], 1), 134232)]
   [],
  StageData.mk 191 []
   [[ModItem.mk 191 1 191 0 []]]
   [(([], 0), 52356021)]
   [(([], 0), 274116)]
   [],
  StageData.mk 179 []
   [[ModItem.mk 179 1 179 0 []]]
   [(([], 0), 55865922)]
   [(([], 0), 312101)]
   [],
  StageData.mk 173 []
   [[ModItem.mk 173 1 173 0 []]]
   [(([], 0), 57803469)]
   [(([], 0), 334125)]
   [],
  StageData.mk 163 []
   [[ModItem.mk 326 2 163 1 [2]]]
   [(([2], 1), 30674847)]
   [(([2], 1), 188190)]
   [],
  StageData.mk 151 []
   [[ModItem.mk 453 3 151 0 [3]]]
   [(([3], 0), 22075056)]
   [(([3], 0), 146193)]
   [],
  StageData.mk 139 []
   [[ModItem.mk 278 2 139 1 [2]]]
   [(([2], 1), 35971224)]
   [(([2], 1), 258786)]
   [],
  StageData.mk 137 []
   [[ModItem.mk 411 3 137 0 [3]]]
   [(([3], 0), 24330901)]
   [(([3], 0), 177598)]
   [],
  StageData.mk 131 []
   [[ModItem.mk 131 1 131 0 [], ModItem.mk 393 3 131 0 [3]]]
   [(([], 0), 76335878), (([3], 0), 25445293)]
   [(([], 0), 582717), (([3], 0), 582717)]
   [],
  StageData.mk 127 []
   [[ModItem.mk 254 2 127 1 [2]]]
   [(([2], 1), 39370079)]
   [(([2], 1), 310001)]
   [],
  StageData.mk 113 []
   [[ModItem.mk 113 1 113 0 []]]
   [(([], 0), 88495576)]
   [(([], 0), 783147)]
   [],
  StageData.mk 107 []
   [[ModItem.mk 321 3 107 0 [3], ModItem.mk 428 4 107 2 [2]]]
   [(([3], 0), 31152648), (([2], 2), 23364486)]
   [(([3], 0), 291147), (([3, 2], 2), 145574), (([2], 2), 218360)]
   [],
  StageData.mk 103 []
   [[ModItem.mk 309 3 103 0 [3]]]
   [(([3], 0), 32362460)]
   [(([3], 0), 314199)]
   [],
  StageData.mk 101 []
   [[ModItem.mk 303 3 101 0 [3], ModItem.mk 404 4 101 2 [2]]]
   [(([3], 0), 33003301), (([2], 2), 24752476)]
   [(([3], 0), 326766), (([3, 2], 2), 163383), (([2], 2), 245075)]
   [],
  StageData.mk 97 []
   [[ModItem.mk 194 2 97 1 [2]]]
   [(([2], 1), 51546392)]
   [(([2], 1), 531407)]
   [],
  StageData.mk 89 []
   [[ModItem.mk 89 1 89 0 []]]
   [(([], 0), 112359551)]
   [(([], 0), 1262467)]
   [],
  StageData.mk 83 []
   [[ModItem.mk 83 1 83 0 [], ModItem.mk 249 3 83 0 [3]]]
   [(([], 0), 120481928), (([3], 0), 40160643)]
   [(([], 0), 1451590), (([3], 0), 1451591)]
   [],
  StageData.mk 79 []
   [[ModItem.mk 158 2 79 1 [2]]]
   [(([2], 1), 63291140)]
   [(([2], 1), 801154)]
   [],
  StageData.mk 73 []
   [[ModItem.mk 146 2 73 1 [2], ModItem.mk 219 3 73 0 [3], ModItem.mk 438 6 73 1 [2, 3]]]
   [(([2], 1), 68493151), (([3], 0), 45662101), (([2, 3], 1), 22831051)]
   [(([2], 1), 938263), (([2, 3], 1), 1563773), (([3], 0), 625509), (([3, 2], 1), 625509)]
   [],
  StageData.mk 71 []
   [[ModItem.mk 284 4 71 2 [2], ModItem.mk 426 6 71 1 [2, 3]]]
   [(([2], 2), 35211268), (([2, 3], 1), 23474179)]
   [(([2], 2), 495934), (([2, 3], 2), 330623), (([2, 3], 1), 330623)]
   [],
  StageData.mk 67 []
   [[ModItem.mk 134 2 67 1 [2]]]
   [(([2], 1), 74626866)]
   [(([2], 1), 1113834)]
   [],
  StageData.mk 61 []
   [[ModItem.mk 183 3 61 0 [3], ModItem.mk 366 6 61 1 [2, 3]]]
   [(([3], 0), 54644809), (([2, 3], 1), 27322405)]
   [(([3], 0), 895817), (([3, 2], 1), 895817), (([2, 3], 1), 447909)]
   [],
  StageData.mk 59 []
   [[ModItem.mk 354 6 59 1 [2, 3], ModItem.mk 413 7 59 0 [7]]]
   [(([2, 3], 1), 28248588), (([7], 0), 24213076)]
   [(([2, 3], 1), 478790), (([2, 3, 7], 1), 136798), (([7], 0), 410392)]
   [],
  StageData.mk 53 []
   [[ModItem.mk 53 1 53 0 [], ModItem.mk 371 7 53 0 [7]]]
   [(([], 0), 188679246), (([7], 0), 26954178)]
   [(([], 0), 3559986), (([7], 0), 1525709)]
   [],
  StageData.mk 47 []
   [[ModItem.mk 141 3 47 0 [3], ModItem.mk 329 7 47 0 [7], ModItem.mk 470 10 47 1 [2, 5]]]
   [(([3], 0), 70921986), (([7], 0), 30395137), (([2, 5], 1), 21276596)]
   [(([3], 0), 1508979), (([3, 7], 0), 431137), (([3, 2, 5], 1), 301796), (([7], 0), 646706), (([7, 2, 5], 1), 129342), (([2, 5], 1), 452694)]
   [],
  StageData.mk 43 []
   [[ModItem.mk 86 2 43 1 [2], ModItem.mk 215 5 43 0 [5], ModItem.mk 473 11 43 0 [11]]]
   [(([2], 1), 116279070), (([5], 0), 46511628), (([11], 0), 21141650)]
   [(([2], 1), 2704165), (([2, 5], 1), 1081666), (([2, 11], 1), 491667), (([5], 0), 1081666), (([5, 11], 0), 196667), (([11], 0), 491667)]
   [],
  StageData.mk 41 []
   [[ModItem.mk 41 1 41 0 [], ModItem.mk 369 9 41 0 [3], ModItem.mk 410 10 41 1 [2, 5]]]
   [(([], 0), 243902440), (([3], 0), 27100272), (([2, 5], 1), 24390244)]
   [(([], 0), 5948840), (([3], 0), 1982948), (([2, 5], 1), 1784652), (([3, 2, 5], 1), 132197)]
   [],
  StageData.mk 37 []
   [[ModItem.mk 74 2 37 1 [2], ModItem.mk 111 3 37 0 [3], ModItem.mk 296 8 37 3 [2]]]
   [(([2], 1), 135135136), (([3], 0), 90090091), (([2], 2), 33783784)]
   [(([2], 1), 3652301), (([2, 3], 1), 2434868), (([2], 2), 2739227), (([3], 0), 2434868), (([3, 2], 2), 608717)]
   [],
  StageData.mk 31 []
   [[ModItem.mk 155 5 31 0 [5], ModItem.mk 186 6 31 1 [2, 3], ModItem.mk 341 11 31 0 [11]]]
   [(([5], 0), 64516130), (([2, 3], 1), 53763441), (([11], 0), 29325514)]
   [(([5], 0), 2081166), (([5, 2, 3], 1), 693722), (([5, 11], 0), 378394), (([2, 3], 1), 1734305), (([2, 3, 11], 1), 315329), (([11], 0), 945985)]
   [],
  StageData.mk 29 []
   [[ModItem.mk 29 1 29 0 [], ModItem.mk 116 4 29 2 [2], ModItem.mk 174 6 29 1 [2, 3], ModItem.mk 261 9 29 0 [3], ModItem.mk 464 16 29 4 [2]]]
   [(([], 0), 344827587), (([2], 2), 107758622), (([2, 3], 1), 57471265), (([3], 0), 38314177)]
   [(([], 0), 11890607), (([2], 2), 12633771), (([2, 3], 1), 7266483), (([3], 0), 3963536), (([2, 3], 2), 3137800), (([3, 2], 2), 165148)]
   [],
  StageData.mk 23 []
   [[ModItem.mk 23 1 23 0 [], ModItem.mk 69 3 23 0 [3], ModItem.mk 138 6 23 1 [2, 3], ModItem.mk 230 10 23 1 [2, 5], ModItem.mk 299 13 23 0 [13], ModItem.mk 345 15 23 0 [3, 5]], [ModItem.mk 414 18 23 1 [2, 3]]]
   [(([], 0), 434782609), (([3], 0), 144927537), (([2, 3], 1), 96618359), (([2, 5], 1), 43478261), (([13], 0), 33444817), (([3, 5], 0), 28985508)]
   [(([], 0), 18903592), (([3], 0), 18903593), (([2, 3], 1), 14702797), (([2, 5], 1), 5671079), (([13], 0), 4362368), (([3, 5], 0), 6301198), (([3, 2], 1), 8401598), (([3, 2, 5], 1), 1260240), (([3, 13], 0), 969415), (([2, 3, 5], 1), 2520480), (([2, 3, 13], 1), 484708), (([2, 5, 13], 1), 290825), (([2, 5, 3], 1), 1680320), (([13, 3, 5], 0), 193883), (([13, 2, 3], 1), 161570), (([3, 5, 2], 1), 420080)]
   [],
  StageData.mk 19 []
   [[ModItem.mk 95 5 19 0 [5], ModItem.mk 114 6 19 1 [2, 3], ModItem.mk 209 11 19 0 [11], ModItem.mk 228 12 19 2 [2, 3], ModItem.mk 285 15 19 0 [3, 5], ModItem.mk 323 17 19 0 [17]], [ModItem.mk 380 20 19 2 [2, 5]]]
   [(([5], 0), 105263158), (([2, 3], 1), 87719299), (([11], 0), 47846890), (([2, 3], 2), 43859650), (([3, 5], 0), 35087720), (([17], 0), 30959753), (([2, 5], 2), 26315790)]
   [(([5], 0), 5540167), (([5, 2, 3], 1), 1846723), (([5, 11], 0), 1007303), (([5, 2, 3], 2), 923362), (([5, 3], 0), 3693445), (([5, 17], 0), 651785), (([2, 3], 1), 4616806), (([2, 3, 11], 1), 839420), (([2, 3], 2), 6925209), (([2, 3, 5], 1), 1846723), (([2, 3, 17], 1), 543154), (([11], 0), 2518258), (([11, 2, 3], 2), 419710), (([11, 3, 5], 0), 335768), (([11, 17], 0), 296266), (([2, 3, 5], 2), 2770086), (([2, 3, 17], 2), 271577), (([3, 5], 0), 1846723), (([3, 5, 17], 0), 217262), (([17], 0), 1629461), (([5, 2], 2), 2770084), (([11, 2, 5], 2), 251826), (([3, 5, 2], 2), 923362), (([17, 2, 5], 2), 162947), (([2, 5], 2), 1385042)]
   [],
  StageData.mk 17 []
   [[ModItem.mk 51 3 17 0 [3], ModItem.mk 68 4 17 2 [2], ModItem.mk 119 7 17 0 [7], ModItem.mk 153 9 17 0 [3], ModItem.mk 204 12 17 2 [2, 3], ModItem.mk 221 13 17 0 [13]], [ModItem.mk 306 18 17 1 [2, 3], ModItem.mk 459 27 17 0 [3]]]
   [(([3], 0), 283224403), (([2], 2), 147058824), (([7], 0), 84033614), (([2, 3], 2), 49019608), (([13], 0), 45248869), (([2, 3], 1), 32679739)]
   [(([3], 0), 29475846), (([3, 2], 2), 13456364), (([3, 7], 0), 3295436), (([3, 13], 0), 2365955), (([2], 2), 8650520), (([2, 7], 2), 2471577), (([2, 3], 2), 15699094), (([2, 13], 2), 1330850), (([7], 0), 4943154), (([7, 3], 0), 1464639), (([7, 2, 3], 2), 823859), (([7, 13], 0), 760486), (([2, 3, 13], 2), 443617), (([13], 0), 2661699), (([3, 2], 1), 7689352), (([7, 2, 3], 1), 549240), (([13, 2, 3], 1), 295745), (([13, 3], 0), 197163), (([2, 3], 1), 3203897)]
   [],
  StageData.mk 13 [ModItem.mk 26 2 13 1 [2], ModItem.mk 39 3 13 0 [3]]
   [[ModItem.mk 65 5 13 0 [5], ModItem.mk 78 6 13 1 [2, 3], ModItem.mk 156 12 13 2 [2, 3], ModItem.mk 260 20 13 2 [2, 5], ModItem.mk 273 21 13 0 [3, 7], ModItem.mk 338 2 169 1 [2]], [ModItem.mk 429 33 13 0 [3, 11], ModItem.mk 455 35 13 0 [5, 7], ModItem.mk 468 36 13 2 [2, 3]]]
   [(([5], 0), 153846154), (([2, 3], 1), 128205129), (([2, 3], 2), 85470087), (([2, 5], 2), 38461539), (([3, 7], 0), 36630037), (([2], 1), 29585799), (([3, 11], 0), 23310024), (([5, 7], 0), 21978022)]
   [(([5], 0), 11834320), (([5, 2, 3], 1), 3944774), (([5, 2, 3], 2), 2629850), (([5, 2], 2), 5917160), (([5, 3, 7], 0), 1127079), (([5, 2], 1), 910333), (([2, 3], 1), 11379154), (([2, 3], 2), 24022660), (([2, 3, 5], 2), 3944774), (([2, 3, 7], 1), 2817696), (([2, 3, 7], 2), 1408848), (([2, 5], 2), 3413747), (([2, 5, 3, 7], 2), 281770), (([3, 7], 0), 2817696), (([3, 7, 2], 1), 216746), (([2], 1), 175064), (([5, 3, 11], 0), 717232), (([5, 7], 0), 5071853), (([2, 3, 11], 1), 1931009), (([2, 3, 5, 7], 1), 563540), (([2, 3, 11], 2), 896540), (([2, 3, 5, 7], 2), 281770), (([2, 5, 3, 11], 2), 179308), (([2, 5, 7], 2), 845309), (([2, 5, 3], 2), 657463), (([3, 7, 11], 0), 512309), (([3, 7, 5], 0), 1127079), (([3, 7, 2], 2), 469616), (([2, 5, 7], 1), 130048), (([3, 11], 0), 1793079), (([3, 11, 5, 7], 0), 102462), (([3, 11, 2], 2), 298847), (([5, 7, 2, 3], 2), 93924)]
   [[(([2, 5], 1), 11834320), (([2, 3], 1), 19723866), (([2, 3], 2), 13149244), (([2, 5], 2), 5917160), (([2, 3, 7], 1), 2817696), (([2], 1), 4551662), (([2, 3, 11], 1), 1793079), (([2, 5, 7], 1), 1690618)], [(([3, 5], 0), 7889547), (([3, 2], 1), 21241087), (([3, 2], 2), 13149244), (([3, 2, 5], 2), 1972387), (([3, 7], 0), 5635391), (([3, 11], 0), 3586158), (([3, 5, 7], 0), 1127079)]],
  StageData.mk 11 [ModItem.mk 11 1 11 0 [], ModItem.mk 33 3 11 0 [3], ModItem.mk 44 4 11 2 [2]]
   [[ModItem.mk 99 9 11 0 [3], ModItem.mk 165 15 11 0 [3, 5], ModItem.mk 176 16 11 4 [2], ModItem.mk 198 18 11 1 [2, 3], ModItem.mk 231 21 11 0 [3, 7], ModItem.mk 308 28 11 2 [2, 7]], [ModItem.mk 330 30 11 1 [2, 3, 5], ModItem.mk 363 3 121 0 [3], ModItem.mk 440 40 11 3 [2, 5]]]
   [(([3], 0), 128558312), (([3, 5], 0), 60606061), (([2], 2), 56818182), (([2, 3], 1), 50505051), (([3, 7], 0), 43290044), (([2, 7], 2), 32467533), (([2, 3, 5], 1), 30303031), (([2, 5], 2), 22727273)]
   [(([3], 0), 11079998), (([3, 5], 0), 10184491), (([3, 2], 2), 1147843), (([3, 2], 1), 9182737), (([3, 7], 0), 7274636), (([3, 2, 7], 2), 655910), (([3, 5, 2], 2), 2066117), (([3, 5, 2], 1), 7346190), (([3, 5, 7], 0), 1574184), (([3, 5, 2, 7], 2), 393546), (([2], 2), 5165290), (([2, 3], 2), 1460891), (([2, 3, 7], 2), 1147843), (([2, 7], 2), 4427391), (([2, 3], 1), 5426164), (([2, 3, 7], 1), 1311820), (([3, 7, 2], 2), 1967730), (([3, 2, 5], 1), 1836548), (([3, 2, 5], 2), 584357), (([2, 3, 5], 2), 2525254), (([2, 5], 2), 4132232), (([2, 3, 5], 1), 5092246), (([3, 7, 2, 5], 1), 787092), (([3, 7, 2, 5], 2), 196773), (([2, 7, 3, 5], 2), 393546), (([2, 7, 3], 2), 178885), (([2, 7, 5], 2), 590319)]
   [[(([3], 0), 23374239), (([3, 5], 0), 11019284), (([2], 2), 10330579), (([2, 3], 1), 9182737), (([3, 7], 0), 7870917), (([2, 7], 2), 5903188), (([2, 3, 5], 1), 5509642), (([2, 5], 2), 4132232)], [(([3], 0), 23374239), (([3, 5], 0), 11019284), (([3, 2], 2), 3443527), (([3, 2], 1), 9182737), (([3, 7], 0), 7870917), (([3, 2, 7], 2), 1967730), (([3, 2, 5], 1), 5509642), (([3, 2, 5], 2), 1377411)], [(([2, 3], 2), 10434930), (([2, 3, 5], 2), 5509642), (([2], 2), 10330579), (([2, 3, 7], 2), 1967730), (([2, 7], 2), 5903188), (([2, 5], 2), 4132232)]],
  StageData.mk 7 [ModItem.mk 14 2 7 1 [2], ModItem.mk 21 3 7 0 [3], ModItem.mk 35 5 7 0 [5], ModItem.mk 56 8 7 3 [2]]
   [[ModItem.mk 63 9 7 0 [3], ModItem.mk 98 2 49 1 [2], ModItem.mk 105 15 7 0 [3, 5], ModItem.mk 140 20 7 2 [2, 5], ModItem.mk 168 24 7 3 [2, 3], ModItem.mk 189 27 7 0 [3]], [ModItem.mk 210 30 7 1 [2, 3, 5], ModItem.mk 224 32 7 5 [2], ModItem.mk 245 5 49 0 [5], ModItem.mk 315 45 7 0 [3, 5], ModItem.mk 336 48 7 4 [2, 3], ModItem.mk 350 50 7 1 [2, 5]], [ModItem.mk 378 54 7 1 [2, 3], ModItem.mk 441 9 49 0 [3]]]
   [(([3], 0), 234315949), (([2], 1), 102040817), (([3, 5], 0), 126984128), (([2, 5], 2), 71428572), (([2, 3], 2), 89285715), (([2, 3, 5], 1), 47619048), (([2], 2), 44642858), (([5], 0), 40816327), (([2, 5], 1), 28571429), (([2, 3], 1), 26455027)]
   [(([3], 0), 54452621), (([3, 2], 1), 18356549), (([3, 5], 0), 59604800), (([3, 2, 5], 2), 2267574), (([3, 2], 2), 11337872), (([2], 1), 2082466), (([2, 3, 5], 1), 22697338), (([2, 5], 2), 23542277), (([2, 3], 2), 40019982), (([2, 3], 1), 7481452), (([3, 5, 2], 2), 13321999), (([2, 5, 3], 2), 16007994), (([3, 2, 5], 1), 7256238), (([2], 2), 8199710), (([2, 5], 1), 6080801), (([3, 5, 2], 1), 20256994), (([2, 3, 5], 2), 8875936), (([5], 0), 832987), (([5, 3], 0), 1480866), (([5, 2, 3], 2), 242955), (([5, 2], 1), 1166181), (([5, 2, 3], 1), 215960), (([2, 5, 3], 1), 431920)]
   [[(([2, 3], 1), 41032286), (([2], 1), 29154519), (([2, 3, 5], 1), 31746034), (([2, 5], 2), 20408164), (([2, 3], 2), 25510205), (([2], 2), 12755103), (([2, 5], 1), 13994170)], [(([3], 0), 66947414), (([3, 2], 1), 17276752), (([3, 5], 0), 40168450), (([3, 2, 5], 2), 6802722), (([3, 2], 2), 29761906), (([3, 2, 5], 1), 16326532)], [(([5, 3], 0), 49670664), (([5, 2], 1), 13994170), (([5, 2], 2), 22959185), (([5, 2, 3], 2), 5102042), (([5, 2, 3], 1), 15117159), (([5], 0), 11661808)], [(([2, 3], 2), 35768278), (([2], 2), 20043733), (([2, 3, 5], 2), 7936509), (([2, 5], 2), 13702625)]],
  StageData.mk 5 [ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2]]
   [[ModItem.mk 75 3 25 0 [3], ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3], ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2]], [ModItem.mk 270 54 5 1 [2, 3], ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2], ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3]]]
   [(([3], 0), 258765435), (([2, 3], 1), 148148150), (([2, 3], 2), 116666668), (([], 0), 80000000), (([2], 2), 81250000)]
   [(([3], 0), 50931365), (([3, 2], 1), 26666667), (([3, 2], 2), 14185188), (([2, 3], 1), 73876547), (([2, 3], 2), 73222234), (([], 0), 640000), (([2], 2), 12050000)]
   [[(([3], 0), 103506175), (([2, 3], 1), 59259260), (([2, 3], 2), 46666668), (([], 0), 32000000), (([2], 2), 32500000)], [(([3], 0), 114172842), (([3, 2], 1), 59259260), (([3, 2], 2), 57500002)], [(([2, 3], 2), 102172844), (([2], 2), 40500000)], [(([2, 3], 1), 116345682), (([2, 3], 2), 57500002)], [(([2, 3], 1), 22202471), (([2, 3], 2), 9333334), (([2], 1), 3200000), (([2], 2), 6500000)]],
  StageData.mk 3 [ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2]]
   [[ModItem.mk 54 2 27 1 [2], ModItem.mk 81 1 81 0 [], ModItem.mk 96 32 3 5 [2], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2]], [ModItem.mk 384 128 3 7 [2]]]
   [(([2], 1), 185185186), (([], 0), 164609055), (([2], 2), 211226854)]
   [(([2], 1), 12955343), (([2], 2), 130089271), (([], 0), 2709615)]
   [[(([2], 1), 123456791), (([], 0), 109739370), (([2], 2), 140817904)], [(([2], 1), 178326477), (([2], 2), 140817904)], [(([2], 1), 41152264), (([], 0), 36579791), (([2], 2), 46939303)], [(([2], 1), 59442160), (([2], 2), 46939303)], [(([2], 2), 76660383)], [(([2], 2), 147676615)]],
  StageData.mk 2 [ModItem.mk 8 1 8 3 []]
   [[ModItem.mk 128 1 128 7 []]]
   [(([], 2), 78125000)]
   [(([], 2), 610352)]
   [[(([], 2), 19531250)]]
]

def baseDeltas947 : List (Nat × Nat) := [(5, 408), (7, 471), (11, 482), (13, 481), (17, 482), (19, 500), (23, 500), (29, 500), (31, 500)]

def tree947 : BBTree :=
  (BBTree.branch 3
    (BBTree.leaf LeafMode.Joint [(5, 406), (7, 474), (11, 481), (17, 481)])
    (BBTree.branch 5
      (BBTree.leaf LeafMode.Joint [(5, 407), (7, 470)])
      (BBTree.branch 9
        (BBTree.leaf LeafMode.Joint [(5, 407)])
        (BBTree.branch 15
          (BBTree.leaf LeafMode.Joint [(5, 407)])
          (BBTree.branch 20
            (BBTree.leaf LeafMode.Joint [(5, 407)])
            (BBTree.branch 30
              (BBTree.leaf LeafMode.Joint [(5, 407)])
              (BBTree.branch 6
                (BBTree.branch 8
                  (BBTree.branch 14
                    (BBTree.branch 18
                      (BBTree.branch 21
                        (BBTree.branch 36
                          (BBTree.leaf LeafMode.Joint [(3, 300), (7, 470)])
                          (BBTree.leaf LeafMode.Joint [(3, 300), (7, 470)]))
                        (BBTree.branch 36
                          (BBTree.leaf LeafMode.Joint [(3, 300), (5, 407), (7, 470)])
                          (BBTree.leaf LeafMode.Joint [(3, 300), (5, 407), (7, 470)])))
                      (BBTree.branch 21
                        (BBTree.branch 36
                          (BBTree.leaf LeafMode.Joint [(3, 300), (7, 470)])
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(5, 409), (7, 469)])
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(5, 409), (7, 469)])
                              (BBTree.leaf LeafMode.Joint [(5, 409), (7, 469)]))))
                        (BBTree.branch 36
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(5, 407), (7, 470)])
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(5, 407), (7, 470)])
                              (BBTree.branch 50
                                (BBTree.leaf LeafMode.Joint [(5, 411), (7, 469)])
                                (BBTree.branch 56
                                  (BBTree.leaf LeafMode.Joint [(5, 410), (7, 469)])
                                  (BBTree.leaf LeafMode.Joint [(5, 410), (7, 469)])))))
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(5, 407), (7, 470)])
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(5, 407), (7, 470)])
                              (BBTree.branch 50
                                (BBTree.leaf LeafMode.Joint [(5, 411), (7, 469)])
                                (BBTree.branch 56
                                  (BBTree.leaf LeafMode.Joint [(5, 410), (7, 469)])
                                  (BBTree.leaf LeafMode.Joint [(5, 410), (7, 469)]))))))))
                    (BBTree.branch 18
                      (BBTree.branch 21
                        (BBTree.leaf LeafMode.Joint [(5, 407)])
                        (BBTree.branch 36
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(3, 326), (13, 482), (17, 486)])
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(3, 330), (13, 483), (17, 485)])
                              (BBTree.branch 50
                                (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                (BBTree.branch 56
                                  (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                  (BBTree.branch 26
                                    (BBTree.branch 33
                                      (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                      (BBTree.branch 39
                                        (BBTree.branch 44
                                          (BBTree.leaf LeafMode.Joint [(3, 330), (5, 409), (7, 472), (11, 483), (13, 482), (17, 485)])
                                          (BBTree.branch 48
                                            (BBTree.leaf LeafMode.Joint [(3, 330), (5, 409), (7, 472), (11, 484), (13, 482), (17, 485)])
                                            (BBTree.leaf LeafMode.Joint [(3, 330), (5, 409), (7, 472), (11, 484), (13, 482), (17, 485)])))
                                        (BBTree.branch 44
                                          (BBTree.leaf LeafMode.Joint [(3, 330), (13, 482), (17, 485)])
                                          (BBTree.branch 48
                                            (BBTree.leaf LeafMode.Joint [(3, 330), (13, 482), (17, 485)])
                                            (BBTree.leaf LeafMode.Joint [(3, 330), (13, 482), (17, 485)])))))
                                    (BBTree.branch 33
                                      (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                      (BBTree.branch 39
                                        (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                        (BBTree.branch 44
                                          (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                          (BBTree.branch 48
                                            (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                            (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)]))))))))))
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(3, 326), (13, 482), (17, 486)])
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(3, 330), (13, 483), (17, 485)])
                              (BBTree.branch 50
                                (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                (BBTree.branch 56
                                  (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                  (BBTree.branch 26
                                    (BBTree.branch 33
                                      (BBTree.leaf LeafMode.Joint [(3, 329), (13, 483), (17, 485)])
                                      (BBTree.branch 39
                                        (BBTree.branch 44
                                          (BBTree.leaf LeafMode.Joint [(3, 330), (5, 409), (7, 472), (11, 483), (13, 482), (17, 485)])
                                          (BBTree.leaf LeafMode.E [(2, 187), (3, 360), (5, 293), (7, 440), (11, 463), (13, 487), (17, 487)]))
                                        (BBTree.leaf LeafMode.E [(2, 186), (3, 374), (5, 294), (7, 426), (11, 464), (13, 486), (17, 486)])))
                                    (BBTree.leaf LeafMode.E [(2, 186), (3, 374), (5, 294), (7, 426), (11, 479), (17, 486)]))))))))
                      (BBTree.branch 21
                        (BBTree.leaf LeafMode.Joint [(5, 407)])
                        (BBTree.branch 36
                          (BBTree.branch 11
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(5, 407), (7, 472), (11, 479)])
                              (BBTree.branch 50
                                (BBTree.leaf LeafMode.Joint [(5, 407), (7, 472), (11, 479)])
                                (BBTree.branch 56
                                  (BBTree.leaf LeafMode.Joint [(5, 407), (7, 472), (11, 479)])
                                  (BBTree.branch 26
                                    (BBTree.branch 33
                                      (BBTree.leaf LeafMode.Joint [(3, 300), (5, 407), (7, 472), (11, 479)])
                                      (BBTree.leaf LeafMode.Joint [(3, 326), (7, 472), (11, 478), (13, 482), (17, 486)]))
                                    (BBTree.branch 33
                                      (BBTree.leaf LeafMode.Joint [(3, 300), (5, 407), (7, 472), (11, 479)])
                                      (BBTree.leaf LeafMode.Joint [(3, 326), (7, 472), (11, 478), (13, 482), (17, 486)]))))))
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(5, 407)])
                              (BBTree.branch 50
                                (BBTree.leaf LeafMode.Joint [(5, 407)])
                                (BBTree.branch 56
                                  (BBTree.branch 26
                                    (BBTree.branch 33
                                      (BBTree.leaf LeafMode.Joint [(7, 470)])
                                      (BBTree.branch 39
                                        (BBTree.branch 44
                                          (BBTree.leaf LeafMode.Joint [(11, 483), (13, 479)])
                                          (BBTree.leaf LeafMode.E [(2, 197), (5, 276), (7, 448), (11, 466), (13, 486), (17, 487)]))
                                        (BBTree.leaf LeafMode.E [(2, 196), (5, 276), (7, 454), (11, 466), (13, 486), (17, 486)])))
                                    (BBTree.leaf LeafMode.E [(2, 200), (5, 300), (7, 480), (11, 480), (13, 480), (17, 480)]))
                                  (BBTree.leaf LeafMode.E [(2, 200), (5, 300), (7, 480), (11, 480), (13, 480), (17, 480)])))))
                          (BBTree.branch 11
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(5, 407), (7, 472), (11, 479)])
                              (BBTree.leaf LeafMode.E [(2, 200), (3, 300), (5, 300), (7, 480), (11, 480), (13, 480), (17, 480)]))
                            (BBTree.leaf LeafMode.E [(2, 200), (3, 300), (5, 300), (7, 480), (11, 480), (13, 480), (17, 480)]))))))
                  (BBTree.branch 14
                    (BBTree.branch 18
                      (BBTree.branch 21
                        (BBTree.branch 36
                          (BBTree.leaf LeafMode.Joint [(3, 300), (7, 470)])
                          (BBTree.leaf LeafMode.Joint [(3, 300), (7, 470)]))
                        (BBTree.branch 36
                          (BBTree.leaf LeafMode.Joint [(3, 300), (5, 407), (7, 470)])
                          (BBTree.leaf LeafMode.Joint [(3, 300), (5, 407), (7, 470)])))
                      (BBTree.branch 21
                        (BBTree.branch 36
                          (BBTree.leaf LeafMode.Joint [(3, 300), (7, 470)])
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(5, 409), (7, 469)])
                            (BBTree.leaf LeafMode.E [(5, 200), (7, 480), (11, 480), (13, 480), (17, 480)])))
                        (BBTree.branch 36
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(5, 407), (7, 470)])
                            (BBTree.leaf LeafMode.E [(5, 200), (7, 480), (11, 480), (13, 480), (17, 480)]))
                          (BBTree.leaf LeafMode.E [(5, 200), (7, 480), (11, 480), (13, 480), (17, 480)]))))
                    (BBTree.branch 18
                      (BBTree.branch 21
                        (BBTree.leaf LeafMode.Joint [(5, 407)])
                        (BBTree.branch 36
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(3, 326), (13, 482), (17, 486)])
                            (BBTree.branch 35
                              (BBTree.leaf LeafMode.Joint [(3, 330), (13, 483), (17, 485)])
                              (BBTree.leaf LeafMode.E [(2, 14), (5, 274), (7, 454), (11, 474), (13, 485), (17, 486)])))
                          (BBTree.leaf LeafMode.E [(5, 300), (7, 480), (11, 480), (13, 480), (17, 480)])))
                      (BBTree.leaf LeafMode.E [(5, 300), (7, 480), (11, 480), (13, 480), (17, 480)]))))
                (BBTree.branch 8
                  (BBTree.branch 14
                    (BBTree.branch 18
                      (BBTree.branch 21
                        (BBTree.branch 36
                          (BBTree.branch 11
                            (BBTree.leaf LeafMode.Joint [(5, 409), (7, 469)])
                            (BBTree.leaf LeafMode.E [(2, 200), (5, 200), (7, 480), (11, 480), (13, 480), (17, 480)]))
                          (BBTree.leaf LeafMode.E [(2, 200), (5, 200), (7, 480), (11, 480), (13, 480), (17, 480)]))
                        (BBTree.leaf LeafMode.E [(2, 200), (5, 200), (7, 480), (11, 480), (13, 480), (17, 480)]))
                      (BBTree.leaf LeafMode.E [(2, 200), (5, 200), (7, 480), (11, 480), (13, 480), (17, 480)]))
                    (BBTree.leaf LeafMode.E [(2, 200), (5, 200), (7, 480), (11, 480), (13, 480), (17, 480)]))
                  (BBTree.leaf LeafMode.E [(2, 200), (5, 200), (7, 480), (11, 480), (13, 480), (17, 480)])))))))))

def comp947 : List (List (Nat × Nat)) := [
  [(3, 0), (4, 3), (5, 0), (6, 0), (7, 3), (8, 0), (9, 0), (10, 3), (11, 0), (12, 5), (13, 3), (14, 0), (15, 0), (16, 3), (17, 5), (18, 0)],
  [(19, 3), (20, 0), (21, 0), (22, 3), (23, 0), (24, 7), (25, 3), (26, 0), (27, 5), (28, 3), (29, 0), (30, 0), (31, 3), (32, 5), (33, 0), (34, 3)],
  [(35, 0), (36, 0), (37, 3), (38, 7), (39, 0), (40, 3), (41, 0), (42, 5), (43, 3), (44, 0), (45, 7), (46, 3), (47, 5), (48, 0), (49, 3), (50, 0)],
  [(51, 0), (52, 3), (53, 0), (54, 0), (55, 3), (56, 0), (57, 5), (58, 3), (59, 7), (60, 11), (61, 3), (62, 5), (63, 0), (64, 3), (65, 0), (66, 7)],
  [(67, 3), (68, 0), (69, 0), (70, 3), (71, 11), (72, 5), (73, 3), (74, 0), (75, 0), (76, 3), (77, 5), (78, 0), (79, 3), (80, 7), (81, 0), (82, 3)],
  [(83, 0), (84, 13), (85, 3), (86, 0), (87, 5), (88, 3), (89, 0), (90, 0), (91, 3), (92, 5), (93, 11), (94, 3), (95, 0), (96, 0), (97, 3), (98, 0)],
  [(99, 0), (100, 3), (101, 7), (102, 5), (103, 3), (104, 11), (105, 0), (106, 3), (107, 5), (108, 7), (109, 3), (110, 13), (111, 0), (112, 3), (113, 0), (114, 0)],
  [(115, 3), (116, 0), (117, 5), (118, 3), (119, 0), (120, 0), (121, 3), (122, 5), (123, 13), (124, 3), (125, 0), (126, 11), (127, 3), (128, 0), (129, 7), (130, 3)],
  [(131, 0), (132, 5), (133, 3), (134, 0), (135, 0), (136, 3), (137, 5), (138, 0), (139, 3), (140, 0), (141, 0), (142, 3), (143, 7), (144, 17), (145, 3), (146, 0)],
  [(147, 5), (148, 3), (149, 13), (150, 7), (151, 3), (152, 5), (153, 0), (154, 3), (155, 0), (156, 0), (157, 3), (158, 0), (159, 11), (160, 3), (161, 17), (162, 5)],
  [(163, 3), (164, 7), (165, 0), (166, 3), (167, 5), (168, 0), (169, 3), (170, 11), (171, 7), (172, 3), (173, 0), (174, 0), (175, 3), (176, 0), (177, 5), (178, 3)],
  [(179, 0), (180, 19), (181, 3), (182, 5), (183, 0), (184, 3), (185, 7), (186, 0), (187, 3), (188, 13), (189, 0), (190, 3), (191, 0), (192, 5), (193, 3), (194, 0)],
  [(195, 17), (196, 3), (197, 5), (198, 0), (199, 3), (200, 0), (201, 13), (202, 3), (203, 11), (204, 0), (205, 3), (206, 7), (207, 5), (208, 3), (209, 0), (210, 0)],
  [(211, 3), (212, 5), (213, 7), (214, 3), (215, 0), (216, 0), (217, 3), (218, 19), (219, 0), (220, 3), (221, 0), (222, 5), (223, 3), (224, 0), (225, 11), (226, 3)],
  [(227, 5), (228, 0), (229, 3), (230, 0), (231, 0), (232, 3), (233, 0), (234, 7), (235, 3), (236, 11), (237, 5), (238, 3), (239, 0), (240, 13), (241, 3), (242, 5)],
  [(243, 0), (244, 3), (245, 0), (246, 17), (247, 3), (248, 7), (249, 0), (250, 3), (251, 0), (252, 5), (253, 3), (254, 0), (255, 7), (256, 3), (257, 5), (258, 11)],
  [(259, 3), (260, 0), (261, 0), (262, 3), (263, 17), (264, 23), (265, 3), (266, 13), (267, 5), (268, 3), (269, 7), (270, 0), (271, 3), (272, 5), (273, 0), (274, 3)],
  [(275, 19), (276, 7), (277, 3), (278, 0), (279, 13), (280, 3), (281, 0), (282, 5), (283, 3), (284, 0), (285, 0), (286, 3), (287, 5), (288, 0), (289, 3), (290, 7)],
  [(291, 11), (292, 3), (293, 0), (294, 19), (295, 3), (296, 0), (297, 5), (298, 3), (299, 0), (300, 0), (301, 3), (302, 5), (303, 0), (304, 3), (305, 13), (306, 0)],
  [(307, 3), (308, 0), (309, 0), (310, 3), (311, 7), (312, 5), (313, 3), (314, 17), (315, 0), (316, 3), (317, 5), (318, 7), (319, 3), (320, 0), (321, 0), (322, 3)],
  [(323, 0), (324, 11), (325, 3), (326, 0), (327, 5), (328, 3), (329, 0), (330, 0), (331, 3), (332, 5), (333, 23), (334, 3), (335, 11), (336, 0), (337, 3), (338, 0)],
  [(339, 7), (340, 3), (341, 0), (342, 5), (343, 3), (344, 13), (345, 0), (346, 3), (347, 5), (348, 17), (349, 3), (350, 0), (351, 19), (352, 3), (353, 7), (354, 0)],
  [(355, 3), (356, 23), (357, 5), (358, 3), (359, 0), (360, 7), (361, 3), (362, 5), (363, 0), (364, 3), (365, 17), (366, 0), (367, 3), (368, 11), (369, 0), (370, 3)],
  [(371, 0), (372, 5), (373, 3), (374, 7), (375, 0), (376, 3), (377, 5), (378, 0), (379, 3), (380, 0), (381, 7), (382, 3), (383, 13), (384, 0), (385, 3), (386, 0)],
  [(387, 5), (388, 3), (389, 19), (390, 11), (391, 3), (392, 5), (393, 0), (394, 3), (395, 7), (396, 13), (397, 3), (398, 0), (399, 17), (400, 3), (401, 11), (402, 5)],
  [(403, 3), (404, 0), (405, 0), (406, 3), (407, 5), (408, 19), (409, 3), (410, 0), (411, 0), (412, 3), (413, 0), (414, 0), (415, 3), (416, 7), (417, 5), (418, 3)],
  [(419, 0), (420, 29), (421, 3), (422, 5), (423, 7), (424, 3), (425, 23), (426, 0), (427, 3), (428, 0), (429, 0), (430, 3), (431, 0), (432, 5), (433, 3), (434, 11)],
  [(435, 13), (436, 3), (437, 5), (438, 0), (439, 3), (440, 0), (441, 0), (442, 3), (443, 0), (444, 7), (445, 3), (446, 19), (447, 5), (448, 3), (449, 29), (450, 17)],
  [(451, 3), (452, 5), (453, 0), (454, 3), (455, 0), (456, 11), (457, 3), (458, 7), (459, 0), (460, 3), (461, 13), (462, 5), (463, 3), (464, 0), (465, 7), (466, 3)],
  [(467, 5), (468, 0), (469, 3), (470, 0), (471, 23), (472, 3), (473, 0)]
]


theorem stages947_sound : checkPoolSound stages947 = true := by decide
theorem stages947_preagg : stages947.all (checkStagePreagg scale) = true := by decide
theorem tree947_ok : checkBBTree scale 1000 500 baseDeltas947 stages947 0 [] [] tree947 = true := by decide
theorem comp947_ok : checkCoverRange 3 473 stages947 comp947 = true := by decide

/-! ## Certificate 2: Infinite `7`-smooth Impossibility (53-leaf Parity-BBMST + Tail) -/

def stages7 : List StageData := [
  StageData.mk 7 [ModItem.mk 14 2 7 1 [2], ModItem.mk 21 3 7 0 [3], ModItem.mk 35 5 7 0 [5], ModItem.mk 56 8 7 3 [2], ModItem.mk 63 9 7 0 [3], ModItem.mk 98 2 49 1 [2], ModItem.mk 105 15 7 0 [3, 5], ModItem.mk 140 20 7 2 [2, 5]]
   [[ModItem.mk 168 24 7 3 [2, 3], ModItem.mk 189 27 7 0 [3], ModItem.mk 210 30 7 1 [2, 3, 5], ModItem.mk 224 32 7 5 [2], ModItem.mk 245 5 49 0 [5], ModItem.mk 315 45 7 0 [3, 5]], [ModItem.mk 336 48 7 4 [2, 3], ModItem.mk 350 50 7 1 [2, 5], ModItem.mk 378 54 7 1 [2, 3], ModItem.mk 441 9 49 0 [3], ModItem.mk 504 72 7 3 [2, 3], ModItem.mk 525 75 7 0 [3, 5]], [ModItem.mk 686 2 343 1 [2], ModItem.mk 735 15 49 0 [3, 5], ModItem.mk 1008 144 7 4 [2, 3], ModItem.mk 1134 162 7 1 [2, 3], ModItem.mk 1260 180 7 2 [2, 3, 5], ModItem.mk 1323 27 49 0 [3]], [ModItem.mk 1344 192 7 6 [2, 3], ModItem.mk 1400 200 7 3 [2, 5], ModItem.mk 1568 32 49 5 [2], ModItem.mk 1680 240 7 4 [2, 3, 5], ModItem.mk 1764 36 49 2 [2, 3], ModItem.mk 2100 300 7 2 [2, 3, 5]], [ModItem.mk 2240 320 7 6 [2, 5], ModItem.mk 2940 60 49 2 [2, 3, 5], ModItem.mk 3150 450 7 1 [2, 3, 5], ModItem.mk 3500 500 7 2 [2, 5], ModItem.mk 3528 72 49 3 [2, 3], ModItem.mk 3675 75 49 0 [3, 5]], [ModItem.mk 3780 540 7 2 [2, 3, 5], ModItem.mk 3920 80 49 4 [2, 5], ModItem.mk 4116 12 343 2 [2, 3], ModItem.mk 4410 90 49 1 [2, 3, 5], ModItem.mk 5250 750 7 1 [2, 3, 5], ModItem.mk 5376 768 7 8 [2, 3]], [ModItem.mk 6048 864 7 5 [2, 3], ModItem.mk 6125 125 49 0 [5], ModItem.mk 6300 900 7 2 [2, 3, 5], ModItem.mk 6720 960 7 6 [2, 3, 5], ModItem.mk 6860 20 343 2 [2, 5], ModItem.mk 7203 3 2401 0 [3]], [ModItem.mk 7560 1080 7 3 [2, 3, 5], ModItem.mk 7938 162 49 1 [2, 3], ModItem.mk 8505 1215 7 0 [3, 5], ModItem.mk 8960 1280 7 8 [2, 5], ModItem.mk 9261 27 343 0 [3], ModItem.mk 10080 1440 7 5 [2, 3, 5]], [ModItem.mk 10500 1500 7 2 [2, 3, 5], ModItem.mk 10584 216 49 3 [2, 3], ModItem.mk 11025 225 49 0 [3, 5], ModItem.mk 12348 36 343 2 [2, 3], ModItem.mk 13125 1875 7 0 [3, 5], ModItem.mk 13440 1920 7 7 [2, 3, 5]], [ModItem.mk 14000 2000 7 4 [2, 5], ModItem.mk 14175 2025 7 0 [3, 5], ModItem.mk 14406 6 2401 1 [2, 3], ModItem.mk 14700 300 49 2 [2, 3, 5], ModItem.mk 15120 2160 7 4 [2, 3, 5], ModItem.mk 15435 45 343 0 [3, 5]], [ModItem.mk 16128 2304 7 8 [2, 3], ModItem.mk 16800 2400 7 5 [2, 3, 5], ModItem.mk 17150 50 343 1 [2, 5], ModItem.mk 17640 360 49 3 [2, 3, 5], ModItem.mk 18816 384 49 7 [2, 3], ModItem.mk 20580 60 343 2 [2, 3, 5]], [ModItem.mk 21168 432 49 4 [2, 3], ModItem.mk 22050 450 49 1 [2, 3, 5], ModItem.mk 22680 3240 7 3 [2, 3, 5], ModItem.mk 23520 480 49 5 [2, 3, 5], ModItem.mk 23625 3375 7 0 [3, 5], ModItem.mk 23814 486 49 1 [2, 3]], [ModItem.mk 24696 72 343 3 [2, 3], ModItem.mk 25088 512 49 9 [2], ModItem.mk 25515 3645 7 0 [3, 5], ModItem.mk 26250 3750 7 1 [2, 3, 5], ModItem.mk 27440 80 343 4 [2, 5], ModItem.mk 28350 4050 7 1 [2, 3, 5]]]
   [(([2, 3], 2), 144718114), (([3], 0), 85612477), (([2, 3, 5], 1), 56153190), (([2], 2), 51419007), (([5], 0), 42448981), (([3, 5], 0), 72133453), (([2, 5], 1), 29154520), (([2, 3], 1), 37647212), (([2], 1), 14577260), (([2, 3, 5], 2), 35640081), (([2, 5], 2), 20667824)]
   [(([2, 3], 2), 100013905), (([2, 3, 5], 2), 96403426), (([3], 0), 13273859), (([3, 2, 5], 1), 2954183), (([3, 2], 2), 8881619), (([3, 5], 0), 24728126), (([2, 3, 5], 1), 33149629), (([2], 2), 8767976), (([2, 5], 2), 12809078), (([5], 0), 932946), (([5, 3], 0), 3277153), (([3, 2], 1), 11314945), (([5, 2, 3], 2), 2225302), (([5, 2], 1), 1313740), (([5, 2, 3], 1), 678572), (([3, 5, 2], 2), 18659947), (([3, 5, 2], 1), 8314083), (([3, 2, 5], 2), 4748542), (([5, 2], 2), 932989), (([2, 5], 1), 4657926), (([2, 5, 3], 1), 6507160), (([2, 5, 3], 2), 11237235), (([2, 3], 1), 11611581), (([2], 1), 42500)]
   [[(([2, 3], 2), 41348040), (([2, 3], 1), 22986703), (([2, 3, 5], 1), 26348556), (([2], 2), 14691146), (([2, 5], 1), 14394005), (([2], 1), 4164932), (([2, 3, 5], 2), 10182888), (([2, 5], 2), 5905096)], [(([3, 2], 2), 46245089), (([3], 0), 24460709), (([3, 2, 5], 1), 18820394), (([3, 5], 0), 24652323), (([3, 2], 1), 12144659), (([3, 2, 5], 2), 12151257)], [(([5, 2, 3], 2), 18452503), (([5, 3], 0), 25501706), (([5, 2, 3], 1), 18195044), (([5, 2], 2), 8843326), (([5], 0), 12128281), (([5, 2], 1), 9162851)], [(([2, 3], 2), 45822101), (([2, 3, 5], 2), 13562727), (([2], 2), 15732379), (([2, 5], 2), 8887189)], [(([3, 2], 2), 23638045), (([3], 0), 24196269), (([3, 2, 5], 1), 7463644), (([3, 5], 0), 15074092), (([3, 2], 1), 11086899), (([3, 2, 5], 2), 7127247)], [(([2, 3], 2), 5906871), (([2, 3], 1), 3283817), (([2, 3, 5], 1), 3764089), (([2], 2), 2098737), (([2, 5], 1), 2056288), (([2], 1), 594991), (([2, 3, 5], 2), 1454706), (([2, 5], 2), 843589)], [(([3, 5, 2], 2), 21400284), (([3, 5], 0), 29544467), (([3, 5, 2], 1), 21249329)], [(([2, 5, 3], 2), 33925460), (([2, 5], 2), 16456823)]],
  StageData.mk 5 [ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2], ModItem.mk 75 3 25 0 [3], ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3]]
   [[ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2], ModItem.mk 270 54 5 1 [2, 3], ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2]], [ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3], ModItem.mk 600 24 25 3 [2, 3], ModItem.mk 800 32 25 5 [2], ModItem.mk 810 162 5 1 [2, 3], ModItem.mk 900 36 25 2 [2, 3]], [ModItem.mk 1080 216 5 3 [2, 3], ModItem.mk 1125 9 125 0 [3], ModItem.mk 1500 12 125 2 [2, 3], ModItem.mk 2000 16 125 4 [2], ModItem.mk 2025 81 25 0 [3], ModItem.mk 2400 96 25 5 [2, 3]], [ModItem.mk 2430 486 5 1 [2, 3], ModItem.mk 3240 648 5 3 [2, 3], ModItem.mk 3840 768 5 8 [2, 3], ModItem.mk 4050 162 25 1 [2, 3], ModItem.mk 4320 864 5 5 [2, 3], ModItem.mk 4500 36 125 2 [2, 3]], [ModItem.mk 4800 192 25 6 [2, 3], ModItem.mk 4860 972 5 2 [2, 3], ModItem.mk 5625 9 625 0 [3], ModItem.mk 7200 288 25 5 [2, 3], ModItem.mk 7680 1536 5 9 [2, 3], ModItem.mk 8000 64 125 6 [2]], [ModItem.mk 9720 1944 5 3 [2, 3], ModItem.mk 10800 432 25 4 [2, 3], ModItem.mk 10935 2187 5 0 [3], ModItem.mk 11250 18 625 1 [2, 3], ModItem.mk 11520 2304 5 8 [2, 3], ModItem.mk 12000 96 125 5 [2, 3]], [ModItem.mk 12800 512 25 9 [2], ModItem.mk 16200 648 25 3 [2, 3], ModItem.mk 16875 27 625 0 [3], ModItem.mk 18225 729 25 0 [3], ModItem.mk 18750 6 3125 1 [2, 3], ModItem.mk 20480 4096 5 12 [2]], [ModItem.mk 21600 864 25 5 [2, 3], ModItem.mk 27000 216 125 3 [2, 3], ModItem.mk 28800 1152 25 7 [2, 3], ModItem.mk 29160 5832 5 3 [2, 3]]]
   [(([], 0), 80000000), (([3], 0), 143092825), (([2], 2), 101269532), (([2, 3], 1), 57389304), (([2, 3], 2), 104060153)]
   [(([], 0), 640000), (([3], 0), 42179521), (([2], 2), 19159848), (([2, 3], 1), 32061417), (([2, 3], 2), 83532959), (([3, 2], 2), 23244931), (([3, 2], 1), 31138311)]
   [[(([], 0), 32000000), (([3], 0), 57237133), (([2], 2), 40507813), (([2, 3], 1), 22955723), (([2, 3], 2), 41624068)], [(([3], 0), 67903800), (([3, 2], 2), 55126675), (([3, 2], 1), 22955723)], [(([2], 2), 48507813), (([2, 3], 2), 67411217)], [(([2, 3], 1), 56907625), (([2, 3], 2), 55126675)], [(([2], 1), 3200000), (([2, 3], 1), 10314863), (([2], 2), 8101563), (([2, 3], 2), 8324823)], [(([3], 0), 13580764), (([3, 2], 2), 11025348), (([3, 2], 1), 4591147)], [(([2, 3], 1), 49654291), (([2, 3], 2), 28083274)], [(([2, 3], 2), 58275396)]],
  StageData.mk 3 [ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2], ModItem.mk 54 2 27 1 [2], ModItem.mk 96 32 3 5 [2]]
   [[ModItem.mk 81 1 81 0 [], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2], ModItem.mk 384 128 3 7 [2], ModItem.mk 576 64 9 6 [2]], [ModItem.mk 648 8 81 3 [2], ModItem.mk 729 1 729 0 [], ModItem.mk 1296 16 81 4 [2], ModItem.mk 1458 2 729 1 [2], ModItem.mk 1728 64 27 6 [2], ModItem.mk 1944 8 243 3 [2]], [ModItem.mk 5184 64 81 6 [2], ModItem.mk 6144 2048 3 11 [2], ModItem.mk 8748 4 2187 2 [2], ModItem.mk 9216 1024 9 10 [2], ModItem.mk 19683 1 19683 0 [], ModItem.mk 26244 4 6561 2 [2]]]
   [(([], 0), 178834530), (([2], 2), 164666366), (([2], 1), 6858711)]
   [(([], 0), 3198182), (([2], 2), 63289964), (([2], 1), 254725)]
   [[(([], 0), 119223020), (([2], 2), 109777579), (([2], 1), 4572474)], [(([2], 1), 64183985), (([2], 2), 109777579)], [(([], 0), 39741008), (([2], 2), 36592531), (([2], 1), 1524158)], [(([2], 1), 21394663), (([2], 2), 36592531)], [(([2], 2), 47289863)], [(([2], 2), 94747690)], [(([2], 1), 7131555), (([2], 2), 12197516)], [(([2], 2), 76891758)]],
  StageData.mk 2 [ModItem.mk 8 1 8 3 []]
   [[ModItem.mk 128 1 128 7 []]]
   [(([], 2), 78125000)]
   [(([], 2), 610352)]
   [[(([], 2), 19531250)]]
]

def tree7L : BBTree :=
  (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])

def tree7RL : BBTree :=
  (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])

def tree7RR : BBTree :=
  (BBTree.branch 9
    (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
    (BBTree.branch 15
      (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
      (BBTree.branch 21
        (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
        (BBTree.branch 35
          (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
          (BBTree.branch 20
            (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
            (BBTree.branch 30
              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
              (BBTree.branch 14
                (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                (BBTree.branch 6
                  (BBTree.branch 8
                    (BBTree.branch 18
                      (BBTree.branch 36
                        (BBTree.branch 50
                          (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                          (BBTree.branch 56
                            (BBTree.branch 63
                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                              (BBTree.branch 75
                                (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                (BBTree.branch 105
                                  (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                  (BBTree.branch 48
                                    (BBTree.branch 54
                                      (BBTree.branch 90
                                        (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                        (BBTree.branch 96
                                          (BBTree.branch 98
                                            (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                            (BBTree.branch 120
                                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                              (BBTree.branch 140
                                                (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                                (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)]))))
                                          (BBTree.branch 98
                                            (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                            (BBTree.branch 120
                                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                              (BBTree.leaf LeafMode.E [(2, 40), (3, 80), (7, 100)])))))
                                      (BBTree.branch 90
                                        (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                        (BBTree.branch 96
                                          (BBTree.branch 98
                                            (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                            (BBTree.branch 120
                                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                              (BBTree.leaf LeafMode.E [(2, 38), (7, 100)])))
                                          (BBTree.leaf LeafMode.E [(2, 39), (7, 100)]))))
                                    (BBTree.branch 54
                                      (BBTree.branch 90
                                        (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                        (BBTree.leaf LeafMode.E [(2, 40), (3, 80), (7, 100)]))
                                      (BBTree.leaf LeafMode.E [(2, 40), (3, 80), (7, 100)]))))))
                            (BBTree.branch 63
                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                              (BBTree.branch 75
                                (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                (BBTree.branch 105
                                  (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                  (BBTree.branch 48
                                    (BBTree.branch 54
                                      (BBTree.leaf LeafMode.Joint [(3, 60), (5, 81), (7, 100)])
                                      (BBTree.leaf LeafMode.Joint [(3, 60), (5, 81), (7, 100)]))
                                    (BBTree.leaf LeafMode.E [(2, 40), (7, 100)])))))))
                        (BBTree.branch 50
                          (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                          (BBTree.branch 56
                            (BBTree.branch 63
                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                              (BBTree.branch 75
                                (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                (BBTree.branch 105
                                  (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                  (BBTree.branch 48
                                    (BBTree.branch 54
                                      (BBTree.branch 90
                                        (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                        (BBTree.leaf LeafMode.E [(2, 41), (7, 100)]))
                                      (BBTree.leaf LeafMode.E [(2, 41), (7, 100)]))
                                    (BBTree.leaf LeafMode.E [(2, 41), (7, 100)])))))
                            (BBTree.branch 63
                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                              (BBTree.branch 75
                                (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                                (BBTree.leaf LeafMode.E [(2, 41), (7, 100)]))))))
                      (BBTree.branch 36
                        (BBTree.branch 50
                          (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                          (BBTree.branch 56
                            (BBTree.branch 63
                              (BBTree.leaf LeafMode.Joint [(5, 81), (7, 100)])
                              (BBTree.leaf LeafMode.E [(2, 37), (7, 100)]))
                            (BBTree.leaf LeafMode.E [(2, 37), (7, 100)])))
                        (BBTree.leaf LeafMode.E [(2, 40), (5, 60), (7, 100)])))
                    (BBTree.leaf LeafMode.E [(5, 60), (7, 100)]))
                  (BBTree.leaf LeafMode.E [(2, 40), (5, 60), (7, 100)])))))))))

def tree7 : BBTree := BBTree.branch 3 tree7L (BBTree.branch 5 tree7RL tree7RR)

def witnesses7 : List (List (Nat × Nat)) := [
  [(1, 0), (2, 0), (3, 0), (4, 3), (5, 0), (6, 0), (7, 3), (8, 0), (9, 0), (10, 3), (12, 5), (14, 0), (15, 0), (16, 3), (18, 0), (20, 0)],
  [(21, 0), (24, 7), (25, 3), (27, 5), (28, 3), (30, 0), (32, 5), (35, 0), (36, 0), (40, 3), (42, 5), (45, 7), (48, 0), (49, 3), (50, 0), (54, 0)],
  [(56, 0), (60, 11), (63, 0), (64, 3), (70, 3), (72, 5), (75, 0), (80, 7), (81, 0), (84, 13), (90, 0), (96, 0), (98, 0), (100, 3), (105, 0), (108, 7)],
  [(112, 3), (120, 0), (125, 0), (126, 11), (128, 0), (135, 0), (140, 0), (144, 17), (147, 5), (150, 7), (160, 3), (162, 5), (168, 0), (175, 3), (180, 19), (189, 0)],
  [(192, 5), (196, 3), (200, 0), (210, 0), (216, 0), (224, 0), (225, 11), (240, 13), (243, 0), (245, 0), (250, 3), (252, 5), (256, 3), (270, 0), (280, 3), (288, 0)],
  [(294, 19), (300, 0), (315, 0), (320, 0), (324, 11), (336, 0), (343, 3), (350, 0), (360, 7), (375, 0), (378, 0), (384, 0), (392, 5), (400, 3), (405, 0), (420, 29)],
  [(432, 5), (441, 0), (448, 3), (450, 17), (480, 31), (486, 7), (490, 3), (500, 7), (504, 0), (512, 5), (525, 0), (540, 23), (560, 19), (567, 5), (576, 0), (588, 11)],
  [(600, 0), (625, 3), (630, 13), (640, 3), (648, 0), (672, 5), (675, 7), (686, 0), (700, 3), (720, 11), (729, 0), (735, 0), (750, 19), (756, 17), (768, 29), (784, 3)],
  [(800, 0), (810, 0), (840, 41), (864, 7), (875, 17), (882, 5), (896, 11), (900, 0), (945, 31), (960, 17), (972, 5), (980, 37), (1000, 3), (1008, 0), (1024, 3), (1029, 29)],
  [(1050, 11), (1080, 0), (1120, 3), (1125, 0), (1134, 0), (1152, 5), (1176, 13), (1200, 7), (1215, 11), (1225, 3), (1250, 41), (1260, 0), (1280, 13), (1296, 0), (1323, 0), (1344, 0)],
  [(1350, 37), (1372, 3), (1400, 0), (1440, 43), (1458, 0), (1470, 17), (1500, 0), (1512, 5), (1536, 7), (1568, 0), (1575, 23), (1600, 3), (1620, 7), (1680, 0), (1701, 41), (1715, 47)],
  [(1728, 0), (1750, 3), (1764, 0), (1792, 3), (1800, 13), (1875, 11), (1890, 19), (1920, 23), (1944, 0), (1960, 3), (2000, 0), (2016, 37), (2025, 0), (2048, 17), (2058, 23), (2100, 0)],
  [(2160, 29), (2187, 5), (2205, 11), (2240, 0), (2250, 7), (2268, 13), (2304, 11), (2352, 5), (2400, 0), (2401, 3), (2430, 0), (2450, 13), (2500, 3), (2520, 71), (2560, 3), (2592, 5)],
  [(2625, 59), (2646, 67), (2688, 19), (2700, 11), (2744, 11), (2800, 3), (2835, 53), (2880, 7), (2916, 19), (2940, 0), (3000, 17), (3024, 23), (3072, 5), (3087, 5), (3125, 7), (3136, 3)],
  [(3150, 0), (3200, 37), (3240, 0), (3360, 11), (3375, 43), (3402, 5), (3430, 3), (3456, 31), (3500, 0), (3528, 0), (3584, 67), (3600, 19), (3645, 23), (3675, 0), (3750, 13), (3780, 0)],
  [(3840, 0), (3888, 7), (3920, 0), (3969, 17), (4000, 3), (4032, 5), (4050, 0), (4096, 3), (4116, 0), (4200, 31), (4320, 0), (4374, 13), (4375, 3), (4410, 0), (4480, 3), (4500, 0)],
  [(4536, 43), (4608, 13), (4704, 97), (4725, 13), (4800, 0), (4802, 5), (4860, 0), (4900, 3), (5000, 73), (5040, 17), (5103, 59), (5120, 7), (5145, 41), (5184, 0), (5250, 0), (5292, 5)],
  [(5376, 0), (5400, 7), (5488, 3), (5600, 23), (5625, 0), (5670, 11), (5760, 41), (5832, 5), (5880, 19), (6000, 11), (6048, 0), (6075, 29), (6125, 0), (6144, 0), (6174, 53), (6250, 3)],
  [(6272, 5), (6300, 0), (6400, 3), (6480, 13), (6561, 11), (6615, 101), (6720, 0), (6750, 23), (6804, 31), (6860, 0), (6912, 5), (7000, 3), (7056, 11), (7168, 3), (7200, 0), (7203, 0)],
  [(7290, 7), (7350, 61), (7500, 7), (7560, 0), (7680, 0), (7776, 103), (7840, 3), (7875, 19), (7938, 0), (8000, 0), (8064, 127), (8100, 17), (8192, 5), (8232, 5), (8400, 53), (8505, 0)],
  [(8575, 3), (8640, 11), (8748, 0), (8750, 11), (8820, 13), (8960, 0), (9000, 47), (9072, 5), (9216, 0), (9261, 0), (9375, 17), (9408, 31), (9450, 41), (9600, 7), (9604, 3), (9720, 0)],
  [(9800, 17), (10000, 3), (10080, 0), (10125, 7), (10206, 137), (10240, 3), (10290, 11), (10368, 89), (10500, 0), (10584, 0), (10752, 5), (10800, 0), (10935, 0), (10976, 29), (11025, 0), (11200, 3)],
  [(11250, 0), (11340, 37), (11520, 0), (11664, 41), (11760, 43), (11907, 5), (12000, 0), (12005, 13), (12096, 13), (12150, 19), (12250, 3), (12288, 7), (12348, 0), (12500, 23), (12544, 3), (12600, 11)],
  [(12800, 0), (12960, 7), (13122, 5), (13125, 0), (13230, 47), (13440, 0), (13500, 13), (13608, 17), (13720, 3), (13824, 43), (14000, 0), (14112, 5), (14175, 0), (14336, 53), (14400, 83), (14406, 0)],
  [(14580, 11), (14700, 0), (15000, 19), (15120, 0), (15309, 67), (15360, 31), (15435, 0), (15552, 5), (15625, 3), (15680, 11), (15750, 17), (15876, 113), (16000, 3), (16128, 0), (16200, 0), (16384, 3)],
  [(16464, 13), (16800, 0), (16807, 3), (16875, 0), (17010, 13), (17150, 0), (17280, 17), (17496, 7), (17500, 3), (17640, 0), (17920, 3), (18000, 7), (18144, 11), (18225, 0), (18375, 11), (18432, 5)],
  [(18522, 5), (18750, 0), (18816, 0), (18900, 103), (19200, 11), (19208, 41), (19440, 59), (19600, 3), (19683, 0), (19845, 19), (20000, 13), (20160, 61), (20250, 101), (20412, 5), (20480, 0), (20580, 0)],
  [(20736, 67), (21000, 97), (21168, 0), (21504, 41), (21600, 0), (21609, 11), (21870, 17), (21875, 67), (21952, 3), (22050, 0), (22400, 71), (22500, 11), (22680, 0), (23040, 7), (23328, 13), (23520, 0)],
  [(23625, 0), (23814, 0), (24000, 23), (24010, 3), (24192, 5), (24300, 7), (24500, 19), (24576, 13), (24696, 0), (25000, 3), (25088, 0), (25200, 13), (25515, 0), (25600, 3), (25725, 23), (25920, 47)],
  [(26244, 0), (26250, 0), (26460, 11), (26880, 37), (27000, 0), (27216, 29), (27440, 0), (27648, 11), (27783, 181), (28000, 3), (28125, 13), (28224, 19), (28350, 0), (28672, 3), (28800, 0), (28812, 5)],
  [(29160, 0), (29400, 127), (30000, 29), (30240, 31), (30375, 79), (30618, 11), (30625, 3), (30870, 29), (31104, 7), (31360, 3), (31500, 251), (31752, 5), (32000, 7), (32400, 11), (32805, 7), (32928, 11)],
  [(33075, 83), (33600, 17), (33614, 23), (33750, 7), (34300, 3), (34560, 13), (34992, 5), (35280, 41), (35840, 43), (36000, 89), (36750, 31), (36864, 17), (37044, 43), (37500, 179), (37632, 5), (37800, 19)],
  [(38416, 3), (39366, 43), (39375, 61), (39690, 163), (40000, 3), (40320, 11), (40960, 3), (41160, 191), (41472, 5), (42000, 167), (42525, 17), (43200, 7), (43218, 13), (43750, 3), (43904, 277), (44100, 193)],
  [(44800, 3), (45360, 257), (45927, 5), (46080, 23), (46305, 37), (46656, 11), (46875, 7), (47040, 13), (47250, 11), (48020, 11), (48600, 13), (49000, 3), (49152, 5), (49392, 5), (50000, 11), (50176, 3)],
  [(50421, 31), (50625, 19), (51200, 13), (51450, 17), (52488, 113), (52500, 13), (52920, 53), (53760, 19), (54000, 17), (54432, 5), (54675, 11), (54880, 3), (55296, 7), (55566, 11), (56000, 47), (56448, 17)],
  [(56700, 151), (58320, 7), (58800, 11), (59049, 17), (59535, 23), (60000, 7), (60025, 3), (60480, 73), (61236, 13), (61440, 11), (61740, 19), (62208, 83), (62500, 3), (63504, 107), (64000, 3), (64512, 5)],
  [(64800, 29), (64827, 5), (65536, 3), (66150, 13), (67228, 3), (67500, 127), (68040, 11), (70000, 3), (70875, 229), (71442, 5), (71680, 3), (72000, 11), (72576, 23), (72900, 211), (73500, 29), (74088, 71)],
  [(75264, 109), (76545, 29), (76800, 7), (76832, 5), (78125, 37), (78400, 3), (78732, 5), (78750, 239), (81000, 7), (81648, 61), (82320, 31), (82944, 19), (83349, 13), (84000, 43), (84375, 11), (84672, 5)],
  [(85750, 3), (86016, 71), (86436, 17), (87480, 23), (87500, 139), (87808, 3), (89600, 11), (90720, 13), (91125, 59), (91875, 53), (93312, 5), (93750, 97), (94080, 83), (94500, 331), (95256, 19), (96000, 101)],
  [(96040, 3), (96768, 103), (97200, 31), (98000, 13), (98304, 7), (99225, 11), (100000, 3), (100352, 5), (100800, 449), (100842, 5), (101250, 13), (102060, 43), (102400, 3), (102900, 131), (103680, 7), (105000, 11)],
  [(107163, 79), (107520, 359), (108000, 61), (108864, 239), (109350, 7), (109375, 3), (109760, 17), (110250, 23), (110592, 5), (111132, 5), (112000, 3), (112500, 7), (112896, 43), (113400, 337), (114688, 3), (115200, 17)],
  [(115248, 53), (116640, 263), (117600, 19), (117649, 3), (118098, 13), (118125, 31), (120000, 107), (121500, 11), (122472, 5), (122500, 3), (122880, 53), (123480, 11), (124416, 13), (125000, 53), (125440, 3), (127008, 389)],
  [(127575, 13), (128000, 59), (128625, 173), (129024, 11), (131072, 5), (131220, 37), (131712, 5), (134400, 13), (136080, 127), (137200, 3), (137781, 23), (138240, 151), (138915, 17), (139968, 7), (142884, 11), (144000, 7)],
  [(144060, 23), (145152, 5), (145800, 17), (147456, 41), (150000, 13), (151200, 11), (151263, 283), (151875, 7), (153090, 53), (153125, 11), (153664, 3), (156250, 3), (156800, 53), (157464, 31), (157500, 19), (158760, 29)],
  [(160000, 3), (161280, 47), (162000, 23), (163840, 3), (165375, 113), (168000, 277), (168070, 3), (168750, 17), (169344, 13), (171500, 71), (172032, 5), (172872, 5), (174960, 11), (175000, 3), (175616, 23), (176400, 17)],
  [(177147, 5), (179200, 3), (180000, 157), (180075, 11), (181440, 19), (182250, 29), (183708, 461), (184320, 7), (186624, 73), (187500, 11), (188160, 11), (189000, 13), (190512, 5), (192080, 19), (193536, 17), (194400, 7)],
  [(196000, 3), (196608, 11), (196830, 19), (196875, 43), (198450, 73), (200000, 7), (200704, 3), (201600, 191), (204800, 149), (205800, 523), (209952, 5), (211680, 23), (214326, 193), (214375, 3), (216090, 41), (217728, 11)],
  [(219520, 3), (220500, 11), (221184, 277), (224000, 17), (225792, 5), (229376, 79), (230400, 11), (230496, 13), (231525, 61), (234375, 31), (235200, 103), (236250, 89), (238140, 13), (240000, 37), (240100, 3), (241920, 41)],
  [(243000, 19), (244944, 17), (245760, 17), (246960, 151), (248832, 5), (250000, 3)]
]

def tail7Scaled : Nat := 26819384


theorem stages7_sound : checkPoolSound stages7 = true := by decide
theorem stages7_preagg : stages7.all (checkStagePreagg scale) = true := by decide
theorem witnesses7_ok : checkSmoothWitnesses [7, 5, 3, 2] stages7 witnesses7 = true := by decide
theorem tail7_eq : ceilDiv (35 * scale) 8 - lowInvSumChunks scale witnesses7 = tail7Scaled := by decide

theorem tree7L_ok : checkBBTree scale 200 0 [] stages7 tail7Scaled [] [3] tree7L = true := by decide
theorem tree7RL_ok : checkBBTree scale 200 0 [] stages7 tail7Scaled [3] [5] tree7RL = true := by decide
theorem tree7RR_ok : checkBBTree scale 200 0 [] stages7 tail7Scaled [5, 3] [] tree7RR = true := by decide
theorem tree7_ok : checkBBTree scale 200 0 [] stages7 tail7Scaled [] [] tree7 = true := by
  simp only [tree7, checkBBTree, tree7L_ok, tree7RL_ok, tree7RR_ok, Bool.and_self]

/-! ## Certificate 3: `omega_lcm_ge_five` (`{2, 3, 5, r}` 1-leaf BBMST + Witnesses) -/

def stages5 : List StageData := [
  StageData.mk 5 []
   [[ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2], ModItem.mk 75 3 25 0 [3]], [ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3], ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2], ModItem.mk 270 54 5 1 [2, 3]], [ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2], ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3], ModItem.mk 600 24 25 3 [2, 3], ModItem.mk 800 32 25 5 [2]], [ModItem.mk 810 162 5 1 [2, 3], ModItem.mk 900 36 25 2 [2, 3], ModItem.mk 1080 216 5 3 [2, 3], ModItem.mk 1125 9 125 0 [3], ModItem.mk 1500 12 125 2 [2, 3], ModItem.mk 2000 16 125 4 [2]]]
   [(([], 0), 2080000000), (([3], 0), 934320991), (([2], 2), 598750000), (([2, 3], 1), 493827164), (([2], 1), 200000000), (([2, 3], 2), 160370374)]
   [(([], 0), 432640000), (([3], 0), 678368413), (([2], 2), 452370000), (([2, 3], 1), 526459274), (([2], 1), 91200000), (([3, 2], 2), 171608662), (([3, 2], 1), 261925930), (([2, 3], 2), 473163272)]
   [],
  StageData.mk 3 []
   [[ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2]], [ModItem.mk 54 2 27 1 [2], ModItem.mk 81 1 81 0 [], ModItem.mk 96 32 3 5 [2], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2]], [ModItem.mk 384 128 3 7 [2], ModItem.mk 576 64 9 6 [2], ModItem.mk 648 8 81 3 [2], ModItem.mk 729 1 729 0 [], ModItem.mk 1296 16 81 4 [2], ModItem.mk 1458 2 729 1 [2]], [ModItem.mk 1728 64 27 6 [2], ModItem.mk 1944 8 243 3 [2]]]
   [(([], 0), 4622770923), (([2], 1), 2414266120), (([2], 2), 748778298)]
   [(([], 0), 2137001104), (([2], 1), 3397856033), (([2], 2), 1927726861)]
   [],
  StageData.mk 2 []
   [[ModItem.mk 8 1 8 3 [], ModItem.mk 128 1 128 7 []]]
   [(([], 2), 1328125000)]
   [(([], 2), 176391602)]
   []
]

def witnesses5 : List (List (Nat × Nat)) := [
  [(1, 0), (2, 0), (3, 0), (4, 3), (5, 0), (6, 0), (8, 0), (9, 0), (10, 3), (12, 5), (15, 0), (16, 3), (18, 0), (20, 0), (24, 7), (25, 3)],
  [(27, 5), (30, 0), (32, 5), (36, 0), (40, 3), (45, 7), (48, 0), (50, 0), (54, 0), (60, 11), (64, 3), (72, 5), (75, 0), (80, 7), (81, 0), (90, 0)],
  [(96, 0), (100, 3), (108, 7), (120, 0), (125, 0), (128, 0), (135, 0), (144, 17), (150, 7), (160, 3), (162, 5), (180, 19), (192, 5), (200, 0), (216, 0), (225, 11)],
  [(240, 13), (243, 0), (250, 3), (256, 3), (270, 0), (288, 0), (300, 0), (320, 0), (324, 11), (360, 7), (375, 0), (384, 0), (400, 3), (405, 0), (432, 5), (450, 17)],
  [(480, 31), (486, 7), (500, 7), (512, 5), (540, 23), (576, 0), (600, 0), (625, 3), (640, 3), (648, 0), (675, 7), (720, 11), (729, 0), (750, 19), (768, 29), (800, 0)],
  [(810, 0), (864, 7), (900, 0), (960, 17), (972, 5), (1000, 3), (1024, 3), (1080, 0), (1125, 0), (1152, 5), (1200, 7), (1215, 11), (1250, 41), (1280, 13), (1296, 0), (1350, 37)],
  [(1440, 43), (1458, 0), (1500, 0), (1536, 7), (1600, 3), (1620, 7), (1728, 0), (1800, 13), (1875, 11), (1920, 23), (1944, 0), (2000, 0)]
]

def tail5R29Scaled : Nat := 1557796100


theorem stages5_sound : checkPoolSound stages5 = true := by decide
theorem stages5_preagg : stages5.all (checkStagePreagg scale) = true := by decide
theorem witnesses5_ok : checkSmoothWitnesses [5, 3, 2] stages5 witnesses5 = true := by decide
theorem tail5R29_eq :
    (ceilDiv (15 * scale) 4 - lowInvSumChunks scale witnesses5) + ceilDiv (15 * scale) 112 =
      tail5R29Scaled := by decide
theorem tree5R29_ok :
    checkBBTree scale 20 0 [] stages5 tail5R29Scaled [] [] (BBTree.leaf LeafMode.Joint [(5, 7)]) = true := by decide

def stages235_11 : List StageData := [
  StageData.mk 11 []
   [[ModItem.mk 11 1 11 0 [], ModItem.mk 33 3 11 0 [3], ModItem.mk 44 4 11 2 [2], ModItem.mk 99 9 11 0 [3], ModItem.mk 165 15 11 0 [3, 5], ModItem.mk 176 16 11 4 [2]], [ModItem.mk 198 18 11 1 [2, 3], ModItem.mk 330 30 11 1 [2, 3, 5], ModItem.mk 363 3 121 0 [3], ModItem.mk 440 40 11 3 [2, 5], ModItem.mk 495 45 11 0 [3, 5], ModItem.mk 660 60 11 2 [2, 3, 5]], [ModItem.mk 704 64 11 6 [2], ModItem.mk 726 6 121 1 [2, 3], ModItem.mk 891 81 11 0 [3], ModItem.mk 1056 96 11 5 [2, 3], ModItem.mk 1089 9 121 0 [3], ModItem.mk 1188 108 11 2 [2, 3]], [ModItem.mk 1331 1 1331 0 [], ModItem.mk 1485 135 11 0 [3, 5], ModItem.mk 1584 144 11 4 [2, 3], ModItem.mk 1650 150 11 1 [2, 3, 5], ModItem.mk 1815 15 121 0 [3, 5]]]
   [(([], 0), 916604059), (([3], 0), 451994698), (([2], 2), 298295456), (([3, 5], 0), 93051731), (([2, 3], 1), 64279156), (([2, 3, 5], 1), 36363638), (([2, 5], 2), 22727273), (([2, 3, 5], 2), 15151516), (([2, 3], 2), 24200338)]
   [(([], 0), 84016301), (([3], 0), 153901879), (([2], 2), 97297408), (([3, 5], 0), 62063018), (([3, 2], 2), 28588818), (([2, 3], 2), 35428192), (([2, 3, 5], 2), 26156140), (([3, 5, 2], 2), 7575765), (([2, 3], 1), 20182250), (([2, 3, 5], 1), 20517398), (([2, 5], 2), 12947376), (([3, 2], 1), 21932324), (([3, 2, 5], 1), 8989810), (([3, 2, 5], 2), 5885302), (([3, 5, 2], 1), 9605702), (([2, 5, 3], 2), 3335241)]
   [],
  StageData.mk 5 []
   [[ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2], ModItem.mk 75 3 25 0 [3]], [ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3], ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2], ModItem.mk 270 54 5 1 [2, 3]], [ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2], ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3], ModItem.mk 600 24 25 3 [2, 3], ModItem.mk 800 32 25 5 [2]], [ModItem.mk 810 162 5 1 [2, 3], ModItem.mk 900 36 25 2 [2, 3], ModItem.mk 1080 216 5 3 [2, 3], ModItem.mk 1125 9 125 0 [3], ModItem.mk 1500 12 125 2 [2, 3], ModItem.mk 2000 16 125 4 [2]]]
   [(([], 0), 2080000000), (([3], 0), 934320991), (([2], 2), 598750000), (([2, 3], 1), 493827164), (([2], 1), 200000000), (([2, 3], 2), 160370374)]
   [(([], 0), 432640000), (([3], 0), 678368413), (([2], 2), 452370000), (([2, 3], 1), 526459274), (([2], 1), 91200000), (([3, 2], 2), 171608662), (([3, 2], 1), 261925930), (([2, 3], 2), 473163272)]
   [],
  StageData.mk 3 []
   [[ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2]], [ModItem.mk 54 2 27 1 [2], ModItem.mk 81 1 81 0 [], ModItem.mk 96 32 3 5 [2], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2]], [ModItem.mk 384 128 3 7 [2], ModItem.mk 576 64 9 6 [2], ModItem.mk 648 8 81 3 [2], ModItem.mk 729 1 729 0 [], ModItem.mk 1296 16 81 4 [2], ModItem.mk 1458 2 729 1 [2]], [ModItem.mk 1728 64 27 6 [2], ModItem.mk 1944 8 243 3 [2]]]
   [(([], 0), 4622770923), (([2], 1), 2414266120), (([2], 2), 748778298)]
   [(([], 0), 2137001104), (([2], 1), 3397856033), (([2], 2), 1927726861)]
   [],
  StageData.mk 2 []
   [[ModItem.mk 8 1 8 3 [], ModItem.mk 128 1 128 7 []]]
   [(([], 2), 1328125000)]
   [(([], 2), 176391602)]
   []
]

def witnesses235_11 : List (List (Nat × Nat)) := [
  [(1, 0), (2, 0), (3, 0), (4, 3), (5, 0), (6, 0), (8, 0), (9, 0), (10, 3), (11, 0), (12, 5), (15, 0), (16, 3), (18, 0), (20, 0), (22, 3)],
  [(24, 7), (25, 3), (27, 5), (30, 0), (32, 5), (33, 0), (36, 0), (40, 3), (44, 0), (45, 7), (48, 0), (50, 0), (54, 0), (55, 3), (60, 11), (64, 3)],
  [(66, 7), (72, 5), (75, 0), (80, 7), (81, 0), (88, 3), (90, 0), (96, 0), (99, 0), (100, 3), (108, 7), (110, 13), (120, 0), (121, 3), (125, 0), (128, 0)],
  [(132, 5), (135, 0), (144, 17), (150, 7), (160, 3), (162, 5), (165, 0), (176, 0), (180, 19), (192, 5), (198, 0), (200, 0), (216, 0), (220, 3), (225, 11), (240, 13)],
  [(242, 5), (243, 0), (250, 3), (256, 3), (264, 23), (270, 0), (275, 19), (288, 0), (297, 5), (300, 0), (320, 0), (324, 11), (330, 0), (352, 3), (360, 7), (363, 0)],
  [(375, 0), (384, 0), (396, 13), (400, 3), (405, 0), (432, 5), (440, 0), (450, 17), (480, 31), (484, 3), (486, 7), (495, 0), (500, 7), (512, 5), (528, 7), (540, 23)],
  [(550, 3), (576, 0), (594, 29), (600, 0), (605, 7), (625, 3), (640, 3), (648, 0), (660, 0), (675, 7), (704, 0), (720, 11), (726, 0), (729, 0), (750, 19), (768, 29)],
  [(792, 5), (800, 0), (810, 0), (825, 13), (864, 7), (880, 3), (891, 0), (900, 0), (960, 17), (968, 13), (972, 5), (990, 7), (1000, 3), (1024, 3), (1056, 0), (1080, 0)],
  [(1089, 0), (1100, 31), (1125, 0), (1152, 5), (1188, 0), (1200, 7), (1210, 3), (1215, 11), (1250, 41), (1280, 13), (1296, 0), (1320, 19), (1331, 0), (1350, 37), (1375, 3), (1408, 3)],
  [(1440, 43), (1452, 5), (1458, 0), (1485, 0), (1500, 0), (1536, 7), (1584, 0), (1600, 3), (1620, 7), (1650, 0), (1728, 0), (1760, 7), (1782, 5), (1800, 13), (1815, 0), (1875, 11)],
  [(1920, 23), (1936, 3), (1944, 0), (1980, 17), (2000, 0)]
]

def tail235_11Scaled : Nat := 431273701


theorem stages235_11_sound : checkPoolSound stages235_11 = true := by decide
theorem stages235_11_preagg : stages235_11.all (checkStagePreagg scale) = true := by decide
theorem witnesses235_11_ok : checkSmoothWitnesses [11, 5, 3, 2] stages235_11 witnesses235_11 = true := by decide
theorem tail235_11_eq :
    ceilDiv (165 * scale) 40 - lowInvSumChunks scale witnesses235_11 =
      tail235_11Scaled := by decide
theorem tree235_11_ok :
    checkBBTree scale 10 0 [] stages235_11 tail235_11Scaled [] [] (BBTree.leaf LeafMode.Joint [(5, 4), (11, 5)]) = true := by decide

def stages235_13 : List StageData := [
  StageData.mk 13 []
   [[ModItem.mk 26 2 13 1 [2], ModItem.mk 39 3 13 0 [3], ModItem.mk 65 5 13 0 [5], ModItem.mk 78 6 13 1 [2, 3], ModItem.mk 156 12 13 2 [2, 3], ModItem.mk 260 20 13 2 [2, 5]], [ModItem.mk 338 2 169 1 [2], ModItem.mk 468 36 13 2 [2, 3], ModItem.mk 585 45 13 0 [3, 5], ModItem.mk 624 48 13 4 [2, 3], ModItem.mk 650 50 13 1 [2, 5], ModItem.mk 936 72 13 3 [2, 3]], [ModItem.mk 975 75 13 0 [3, 5]]]
   [(([2], 1), 414201184), (([3], 0), 256410257), (([5], 0), 153846154), (([2, 3], 1), 128205129), (([2, 3], 2), 112179490), (([2, 5], 2), 38461539), (([3, 5], 0), 27350429), (([2, 5], 1), 15384616)]
   [(([2], 1), 34312525), (([2, 3], 1), 50826886), (([2, 5], 1), 15566683), (([2, 3], 2), 55157295), (([2, 5], 2), 10514339), (([3], 0), 19723866), (([3, 5], 0), 14727156), (([3, 2], 1), 21241087), (([3, 2], 2), 17258384), (([3, 2, 5], 2), 1972387), (([5], 0), 11834320), (([5, 2, 3], 1), 3944774), (([5, 2, 3], 2), 3451679), (([5, 2], 2), 5917160), (([2, 3, 5], 2), 6574629), (([2, 3, 5], 1), 5158553), (([3, 2, 5], 1), 788955), (([5, 2], 1), 3277197), (([5, 3], 0), 4207759), (([2, 5, 3], 2), 2596980), (([3, 5, 2], 2), 493098), (([3, 5, 2], 1), 262985), (([2, 5, 3], 1), 788955)]
   [],
  StageData.mk 5 []
   [[ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2], ModItem.mk 75 3 25 0 [3]], [ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3], ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2], ModItem.mk 270 54 5 1 [2, 3]], [ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2], ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3], ModItem.mk 600 24 25 3 [2, 3], ModItem.mk 800 32 25 5 [2]], [ModItem.mk 810 162 5 1 [2, 3], ModItem.mk 900 36 25 2 [2, 3]]]
   [(([], 0), 2080000000), (([3], 0), 925432102), (([2], 2), 593750000), (([2, 3], 1), 493827164), (([2], 1), 200000000), (([2, 3], 2), 144444447)]
   [(([], 0), 432640000), (([3], 0), 668610383), (([2], 2), 446750000), (([2, 3], 1), 521758038), (([2], 1), 91200000), (([3, 2], 2), 157406185), (([3, 2], 1), 261925930), (([2, 3], 2), 426259299)]
   [],
  StageData.mk 3 []
   [[ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2]], [ModItem.mk 54 2 27 1 [2], ModItem.mk 81 1 81 0 [], ModItem.mk 96 32 3 5 [2], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2]], [ModItem.mk 384 128 3 7 [2], ModItem.mk 576 64 9 6 [2], ModItem.mk 648 8 81 3 [2], ModItem.mk 729 1 729 0 []]]
   [(([], 0), 4622770923), (([2], 1), 2407407409), (([2], 2), 730131177)]
   [(([], 0), 2137001104), (([2], 1), 3384900688), (([2], 2), 1858828370)]
   [],
  StageData.mk 2 []
   [[ModItem.mk 8 1 8 3 [], ModItem.mk 128 1 128 7 []]]
   [(([], 2), 1328125000)]
   [(([], 2), 176391602)]
   []
]

def witnesses235_13 : List (List (Nat × Nat)) := [
  [(1, 0), (2, 0), (3, 0), (4, 3), (5, 0), (6, 0), (8, 0), (9, 0), (10, 3), (12, 5), (13, 3), (15, 0), (16, 3), (18, 0), (20, 0), (24, 7)],
  [(25, 3), (26, 0), (27, 5), (30, 0), (32, 5), (36, 0), (39, 0), (40, 3), (45, 7), (48, 0), (50, 0), (52, 3), (54, 0), (60, 11), (64, 3), (65, 0)],
  [(72, 5), (75, 0), (78, 0), (80, 7), (81, 0), (90, 0), (96, 0), (100, 3), (104, 11), (108, 7), (117, 5), (120, 0), (125, 0), (128, 0), (130, 3), (135, 0)],
  [(144, 17), (150, 7), (156, 0), (160, 3), (162, 5), (169, 3), (180, 19), (192, 5), (195, 17), (200, 0), (208, 3), (216, 0), (225, 11), (234, 7), (240, 13), (243, 0)],
  [(250, 3), (256, 3), (260, 0), (270, 0), (288, 0), (300, 0), (312, 5), (320, 0), (324, 11), (325, 3), (338, 0), (351, 19), (360, 7), (375, 0), (384, 0), (390, 11)],
  [(400, 3), (405, 0), (416, 7), (432, 5), (450, 17), (468, 0), (480, 31), (486, 7), (500, 7), (507, 5), (512, 5), (520, 3), (540, 23), (576, 0), (585, 0), (600, 0)],
  [(624, 0), (625, 3), (640, 3), (648, 0), (650, 0), (675, 7), (676, 3), (702, 5), (720, 11), (729, 0), (750, 19), (768, 29), (780, 7), (800, 0), (810, 0), (832, 3)],
  [(845, 19), (864, 7), (900, 0), (936, 0), (960, 17), (972, 5), (975, 0), (1000, 3)]
]

def tail235_13Scaled : Nat := 685989318


theorem stages235_13_sound : checkPoolSound stages235_13 = true := by decide
theorem stages235_13_preagg : stages235_13.all (checkStagePreagg scale) = true := by decide
theorem witnesses235_13_ok : checkSmoothWitnesses [13, 5, 3, 2] stages235_13 witnesses235_13 = true := by decide
theorem tail235_13_eq :
    ceilDiv (195 * scale) 48 - lowInvSumChunks scale witnesses235_13 =
      tail235_13Scaled := by decide
theorem tree235_13_ok :
    checkBBTree scale 10 0 [] stages235_13 tail235_13Scaled [] [] (BBTree.leaf LeafMode.Joint [(5, 4), (13, 5)]) = true := by decide

def stages235_17 : List StageData := [
  StageData.mk 17 []
   [[ModItem.mk 51 3 17 0 [3], ModItem.mk 68 4 17 2 [2], ModItem.mk 153 9 17 0 [3], ModItem.mk 204 12 17 2 [2, 3], ModItem.mk 306 18 17 1 [2, 3], ModItem.mk 459 27 17 0 [3]], [ModItem.mk 510 30 17 1 [2, 3, 5], ModItem.mk 680 40 17 3 [2, 5], ModItem.mk 765 45 17 0 [3, 5]]]
   [(([3], 0), 283224403), (([2], 2), 147058824), (([2, 3], 2), 49019608), (([2, 3], 1), 32679739), (([2, 3, 5], 1), 19607844), (([2, 5], 2), 14705883), (([3, 5], 0), 13071896)]
   [(([3], 0), 29475846), (([3, 2], 2), 13456364), (([3, 2], 1), 7689352), (([2], 2), 8650520), (([2, 3], 2), 15699094), (([2, 3], 1), 3203897), (([3, 2, 5], 1), 3332054), (([3, 2, 5], 2), 833014), (([3, 5], 0), 4357302), (([2, 3, 5], 2), 4421380), (([2, 5], 2), 2595156), (([2, 3, 5], 1), 3460211), (([2, 5, 3], 2), 192234)]
   [],
  StageData.mk 5 []
   [[ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2], ModItem.mk 75 3 25 0 [3]], [ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3], ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2], ModItem.mk 270 54 5 1 [2, 3]], [ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2], ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3], ModItem.mk 600 24 25 3 [2, 3], ModItem.mk 800 32 25 5 [2]], [ModItem.mk 810 162 5 1 [2, 3], ModItem.mk 900 36 25 2 [2, 3]]]
   [(([], 0), 2080000000), (([3], 0), 925432102), (([2], 2), 593750000), (([2, 3], 1), 493827164), (([2], 1), 200000000), (([2, 3], 2), 144444447)]
   [(([], 0), 432640000), (([3], 0), 668610383), (([2], 2), 446750000), (([2, 3], 1), 521758038), (([2], 1), 91200000), (([3, 2], 2), 157406185), (([3, 2], 1), 261925930), (([2, 3], 2), 426259299)]
   [],
  StageData.mk 3 []
   [[ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2]], [ModItem.mk 54 2 27 1 [2], ModItem.mk 81 1 81 0 [], ModItem.mk 96 32 3 5 [2], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2]], [ModItem.mk 384 128 3 7 [2], ModItem.mk 576 64 9 6 [2], ModItem.mk 648 8 81 3 [2], ModItem.mk 729 1 729 0 []]]
   [(([], 0), 4622770923), (([2], 1), 2407407409), (([2], 2), 730131177)]
   [(([], 0), 2137001104), (([2], 1), 3384900688), (([2], 2), 1858828370)]
   [],
  StageData.mk 2 []
   [[ModItem.mk 8 1 8 3 [], ModItem.mk 128 1 128 7 []]]
   [(([], 2), 1328125000)]
   [(([], 2), 176391602)]
   []
]

def witnesses235_17 : List (List (Nat × Nat)) := [
  [(1, 0), (2, 0), (3, 0), (4, 3), (5, 0), (6, 0), (8, 0), (9, 0), (10, 3), (12, 5), (15, 0), (16, 3), (17, 5), (18, 0), (20, 0), (24, 7)],
  [(25, 3), (27, 5), (30, 0), (32, 5), (34, 3), (36, 0), (40, 3), (45, 7), (48, 0), (50, 0), (51, 0), (54, 0), (60, 11), (64, 3), (68, 0), (72, 5)],
  [(75, 0), (80, 7), (81, 0), (85, 3), (90, 0), (96, 0), (100, 3), (102, 5), (108, 7), (120, 0), (125, 0), (128, 0), (135, 0), (136, 3), (144, 17), (150, 7)],
  [(153, 0), (160, 3), (162, 5), (170, 11), (180, 19), (192, 5), (200, 0), (204, 0), (216, 0), (225, 11), (240, 13), (243, 0), (250, 3), (255, 7), (256, 3), (270, 0)],
  [(272, 5), (288, 0), (289, 3), (300, 0), (306, 0), (320, 0), (324, 11), (340, 3), (360, 7), (375, 0), (384, 0), (400, 3), (405, 0), (408, 19), (425, 23), (432, 5)],
  [(450, 17), (459, 0), (480, 31), (486, 7), (500, 7), (510, 0), (512, 5), (540, 23), (544, 3), (576, 0), (578, 13), (600, 0), (612, 5), (625, 3), (640, 3), (648, 0)],
  [(675, 7), (680, 0), (720, 11), (729, 0), (750, 19), (765, 0), (768, 29), (800, 0), (810, 0), (816, 23), (850, 3), (864, 7), (867, 5), (900, 0), (918, 11), (960, 17)],
  [(972, 5), (1000, 3)]
]

def tail235_17Scaled : Nat := 641521895


theorem stages235_17_sound : checkPoolSound stages235_17 = true := by decide
theorem stages235_17_preagg : stages235_17.all (checkStagePreagg scale) = true := by decide
theorem witnesses235_17_ok : checkSmoothWitnesses [17, 5, 3, 2] stages235_17 witnesses235_17 = true := by decide
theorem tail235_17_eq :
    ceilDiv (255 * scale) 64 - lowInvSumChunks scale witnesses235_17 =
      tail235_17Scaled := by decide
theorem tree235_17_ok :
    checkBBTree scale 10 0 [] stages235_17 tail235_17Scaled [] [] (BBTree.leaf LeafMode.Joint [(5, 4), (17, 5)]) = true := by decide

def stages235_19 : List StageData := [
  StageData.mk 19 []
   [[ModItem.mk 95 5 19 0 [5], ModItem.mk 114 6 19 1 [2, 3], ModItem.mk 228 12 19 2 [2, 3], ModItem.mk 285 15 19 0 [3, 5], ModItem.mk 380 20 19 2 [2, 5], ModItem.mk 608 32 19 5 [2]], [ModItem.mk 950 50 19 1 [2, 5]]]
   [(([5], 0), 105263158), (([2, 3], 1), 87719299), (([2, 3], 2), 43859650), (([3, 5], 0), 35087720), (([2, 5], 2), 26315790), (([2], 2), 16447369), (([2, 5], 1), 10526316)]
   [(([5], 0), 5540167), (([5, 2, 3], 1), 1846723), (([5, 2, 3], 2), 923362), (([5, 3], 0), 3693445), (([5, 2], 2), 3116345), (([2, 3], 1), 4616806), (([2, 3], 2), 8079411), (([2, 3, 5], 1), 2216068), (([2, 3, 5], 2), 2954759), (([3, 5], 0), 1846723), (([3, 5, 2], 2), 1038783), (([2, 5], 2), 2354573), (([2], 2), 865651), (([5, 2], 1), 1108034), (([3, 5, 2], 1), 369345), (([2, 5], 1), 554017)]
   [],
  StageData.mk 5 []
   [[ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2], ModItem.mk 75 3 25 0 [3]], [ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3], ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2], ModItem.mk 270 54 5 1 [2, 3]], [ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2], ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3], ModItem.mk 600 24 25 3 [2, 3], ModItem.mk 800 32 25 5 [2]], [ModItem.mk 810 162 5 1 [2, 3], ModItem.mk 900 36 25 2 [2, 3]]]
   [(([], 0), 2080000000), (([3], 0), 925432102), (([2], 2), 593750000), (([2, 3], 1), 493827164), (([2], 1), 200000000), (([2, 3], 2), 144444447)]
   [(([], 0), 432640000), (([3], 0), 668610383), (([2], 2), 446750000), (([2, 3], 1), 521758038), (([2], 1), 91200000), (([3, 2], 2), 157406185), (([3, 2], 1), 261925930), (([2, 3], 2), 426259299)]
   [],
  StageData.mk 3 []
   [[ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2]], [ModItem.mk 54 2 27 1 [2], ModItem.mk 81 1 81 0 [], ModItem.mk 96 32 3 5 [2], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2]], [ModItem.mk 384 128 3 7 [2], ModItem.mk 576 64 9 6 [2], ModItem.mk 648 8 81 3 [2], ModItem.mk 729 1 729 0 []]]
   [(([], 0), 4622770923), (([2], 1), 2407407409), (([2], 2), 730131177)]
   [(([], 0), 2137001104), (([2], 1), 3384900688), (([2], 2), 1858828370)]
   [],
  StageData.mk 2 []
   [[ModItem.mk 8 1 8 3 [], ModItem.mk 128 1 128 7 []]]
   [(([], 2), 1328125000)]
   [(([], 2), 176391602)]
   []
]

def witnesses235_19 : List (List (Nat × Nat)) := [
  [(1, 0), (2, 0), (3, 0), (4, 3), (5, 0), (6, 0), (8, 0), (9, 0), (10, 3), (12, 5), (15, 0), (16, 3), (18, 0), (19, 3), (20, 0), (24, 7)],
  [(25, 3), (27, 5), (30, 0), (32, 5), (36, 0), (38, 7), (40, 3), (45, 7), (48, 0), (50, 0), (54, 0), (57, 5), (60, 11), (64, 3), (72, 5), (75, 0)],
  [(76, 3), (80, 7), (81, 0), (90, 0), (95, 0), (96, 0), (100, 3), (108, 7), (114, 0), (120, 0), (125, 0), (128, 0), (135, 0), (144, 17), (150, 7), (152, 5)],
  [(160, 3), (162, 5), (171, 7), (180, 19), (190, 3), (192, 5), (200, 0), (216, 0), (225, 11), (228, 0), (240, 13), (243, 0), (250, 3), (256, 3), (270, 0), (285, 0)],
  [(288, 0), (300, 0), (304, 3), (320, 0), (324, 11), (342, 5), (360, 7), (361, 3), (375, 0), (380, 0), (384, 0), (400, 3), (405, 0), (432, 5), (450, 17), (456, 11)],
  [(475, 3), (480, 31), (486, 7), (500, 7), (512, 5), (513, 13), (540, 23), (570, 7), (576, 0), (600, 0), (608, 0), (625, 3), (640, 3), (648, 0), (675, 7), (684, 37)],
  [(720, 11), (722, 5), (729, 0), (750, 19), (760, 3), (768, 29), (800, 0), (810, 0), (855, 29), (864, 7), (900, 0), (912, 5), (950, 0), (960, 17), (972, 5), (1000, 3)]
]

def tail235_19Scaled : Nat := 624614214


theorem stages235_19_sound : checkPoolSound stages235_19 = true := by decide
theorem stages235_19_preagg : stages235_19.all (checkStagePreagg scale) = true := by decide
theorem witnesses235_19_ok : checkSmoothWitnesses [19, 5, 3, 2] stages235_19 witnesses235_19 = true := by decide
theorem tail235_19_eq :
    ceilDiv (285 * scale) 72 - lowInvSumChunks scale witnesses235_19 =
      tail235_19Scaled := by decide
theorem tree235_19_ok :
    checkBBTree scale 10 0 [] stages235_19 tail235_19Scaled [] [] (BBTree.leaf LeafMode.Joint [(5, 4), (19, 5)]) = true := by decide

def stages235_23 : List StageData := [
  StageData.mk 23 []
   [[ModItem.mk 23 1 23 0 [], ModItem.mk 69 3 23 0 [3], ModItem.mk 138 6 23 1 [2, 3], ModItem.mk 230 10 23 1 [2, 5], ModItem.mk 345 15 23 0 [3, 5], ModItem.mk 414 18 23 1 [2, 3]], [ModItem.mk 575 25 23 0 [5], ModItem.mk 690 30 23 1 [2, 3, 5], ModItem.mk 828 36 23 2 [2, 3]]]
   [(([], 0), 434782609), (([3], 0), 144927537), (([2, 3], 1), 96618359), (([2, 5], 1), 43478261), (([3, 5], 0), 28985508), (([5], 0), 17391305), (([2, 3, 5], 1), 14492754), (([2, 3], 2), 12077295)]
   [(([], 0), 18903592), (([3], 0), 18903593), (([2, 3], 1), 14702797), (([2, 5], 1), 6427223), (([3, 5], 0), 7309390), (([3, 2], 1), 8401598), (([3, 2, 5], 1), 2520480), (([2, 3, 5], 1), 6427224), (([2, 5, 3], 1), 2940560), (([3, 5, 2], 1), 1680320), (([5], 0), 2268432), (([2, 3], 2), 3675700), (([3, 2], 2), 1050200), (([2, 5, 3], 2), 210040), (([3, 5, 2], 2), 210040), (([5, 2, 3], 1), 252048), (([5, 2, 3], 2), 42008), (([2, 3, 5], 2), 210040)]
   [],
  StageData.mk 5 []
   [[ModItem.mk 5 1 5 0 [], ModItem.mk 15 3 5 0 [3], ModItem.mk 20 4 5 2 [2], ModItem.mk 30 6 5 1 [2, 3], ModItem.mk 50 2 25 1 [2], ModItem.mk 75 3 25 0 [3]], [ModItem.mk 90 18 5 1 [2, 3], ModItem.mk 120 24 5 3 [2, 3], ModItem.mk 125 1 125 0 [], ModItem.mk 135 27 5 0 [3], ModItem.mk 200 8 25 3 [2], ModItem.mk 270 54 5 1 [2, 3]], [ModItem.mk 300 12 25 2 [2, 3], ModItem.mk 320 64 5 6 [2], ModItem.mk 375 3 125 0 [3], ModItem.mk 405 81 5 0 [3], ModItem.mk 600 24 25 3 [2, 3], ModItem.mk 800 32 25 5 [2]], [ModItem.mk 810 162 5 1 [2, 3], ModItem.mk 900 36 25 2 [2, 3]]]
   [(([], 0), 2080000000), (([3], 0), 925432102), (([2], 2), 593750000), (([2, 3], 1), 493827164), (([2], 1), 200000000), (([2, 3], 2), 144444447)]
   [(([], 0), 432640000), (([3], 0), 668610383), (([2], 2), 446750000), (([2, 3], 1), 521758038), (([2], 1), 91200000), (([3, 2], 2), 157406185), (([3, 2], 1), 261925930), (([2, 3], 2), 426259299)]
   [],
  StageData.mk 3 []
   [[ModItem.mk 3 1 3 0 [], ModItem.mk 6 2 3 1 [2], ModItem.mk 9 1 9 0 [], ModItem.mk 18 2 9 1 [2], ModItem.mk 36 4 9 2 [2], ModItem.mk 48 16 3 4 [2]], [ModItem.mk 54 2 27 1 [2], ModItem.mk 81 1 81 0 [], ModItem.mk 96 32 3 5 [2], ModItem.mk 216 8 27 3 [2], ModItem.mk 243 1 243 0 [], ModItem.mk 288 32 9 5 [2]], [ModItem.mk 384 128 3 7 [2], ModItem.mk 576 64 9 6 [2], ModItem.mk 648 8 81 3 [2], ModItem.mk 729 1 729 0 []]]
   [(([], 0), 4622770923), (([2], 1), 2407407409), (([2], 2), 730131177)]
   [(([], 0), 2137001104), (([2], 1), 3384900688), (([2], 2), 1858828370)]
   [],
  StageData.mk 2 []
   [[ModItem.mk 8 1 8 3 [], ModItem.mk 128 1 128 7 []]]
   [(([], 2), 1328125000)]
   [(([], 2), 176391602)]
   []
]

def witnesses235_23 : List (List (Nat × Nat)) := [
  [(1, 0), (2, 0), (3, 0), (4, 3), (5, 0), (6, 0), (8, 0), (9, 0), (10, 3), (12, 5), (15, 0), (16, 3), (18, 0), (20, 0), (23, 0), (24, 7)],
  [(25, 3), (27, 5), (30, 0), (32, 5), (36, 0), (40, 3), (45, 7), (46, 3), (48, 0), (50, 0), (54, 0), (60, 11), (64, 3), (69, 0), (72, 5), (75, 0)],
  [(80, 7), (81, 0), (90, 0), (92, 5), (96, 0), (100, 3), (108, 7), (115, 3), (120, 0), (125, 0), (128, 0), (135, 0), (138, 0), (144, 17), (150, 7), (160, 3)],
  [(162, 5), (180, 19), (184, 3), (192, 5), (200, 0), (207, 5), (216, 0), (225, 11), (230, 0), (240, 13), (243, 0), (250, 3), (256, 3), (270, 0), (276, 7), (288, 0)],
  [(300, 0), (320, 0), (324, 11), (345, 0), (360, 7), (368, 11), (375, 0), (384, 0), (400, 3), (405, 0), (414, 0), (432, 5), (450, 17), (460, 3), (480, 31), (486, 7)],
  [(500, 7), (512, 5), (529, 3), (540, 23), (552, 5), (575, 0), (576, 0), (600, 0), (621, 11), (625, 3), (640, 3), (648, 0), (675, 7), (690, 0), (720, 11), (729, 0)],
  [(736, 3), (750, 19), (768, 29), (800, 0), (810, 0), (828, 0), (864, 7), (900, 0), (920, 7), (960, 17), (972, 5), (1000, 3)]
]

def tail235_23Scaled : Nat := 607403133


theorem stages235_23_sound : checkPoolSound stages235_23 = true := by decide
theorem stages235_23_preagg : stages235_23.all (checkStagePreagg scale) = true := by decide
theorem witnesses235_23_ok : checkSmoothWitnesses [23, 5, 3, 2] stages235_23 witnesses235_23 = true := by decide
theorem tail235_23_eq :
    ceilDiv (345 * scale) 88 - lowInvSumChunks scale witnesses235_23 =
      tail235_23Scaled := by decide
theorem tree235_23_ok :
    checkBBTree scale 10 0 [] stages235_23 tail235_23Scaled [] [] (BBTree.leaf LeafMode.Joint [(5, 4), (23, 5)]) = true := by decide

def comp23 : List (List (Nat × Nat)) := [
  [(4, 3), (12, 5), (16, 3), (24, 7), (27, 5), (32, 5), (64, 3), (72, 5), (108, 7), (144, 17), (162, 5), (192, 5), (256, 3), (324, 11), (432, 5), (486, 7)],
  [(512, 5)]
]

def comp237 : List (List (Nat × Nat)) := [
  [(4, 3), (7, 3), (12, 5), (16, 3), (24, 7), (27, 5), (28, 3), (32, 5), (42, 5), (49, 3), (64, 3), (72, 5), (84, 13), (108, 7), (112, 3), (126, 11)],
  [(144, 17), (147, 5), (162, 5), (192, 5), (196, 3), (252, 5), (256, 3), (294, 19), (324, 11), (343, 3), (392, 5), (432, 5), (448, 3)]
]


theorem comp23_ok : checkCompositesOnly [3, 2] comp23 = true := by decide
theorem comp23_sum_ok :
    ceilDiv (143 * scale) 40 - ceilDiv (3 * scale) 2 - lowInvSumChunks scale comp23 <
      (3 * scale) / 2 := by decide
theorem comp237_ok : checkCompositesOnly [7, 3, 2] comp237 = true := by decide
theorem comp237_sum_ok :
    ceilDiv (77 * scale) 20 - ceilDiv (3 * scale) 2 - lowInvSumChunks scale comp237 <
      (3 * scale) / 2 := by decide

end BBMSTData
end Erdos273
