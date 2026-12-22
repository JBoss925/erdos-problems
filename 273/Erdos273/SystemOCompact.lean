module

public import Erdos273.Basic

/-!
# Erdős Problem #273 — Compact System O World Record (252 Congruences, `max p = 604,801`)

This module formally verifies our compact **System O** world record
(`273/data/wild_copy_kill/system_O_compact_verified.json`): an explicit **252-congruence**,
**17-smooth** strict covering system of `ℤ` whose moduli are distinct integers `q ≥ 3` with
`2 * q + 1` prime and **`2 * q + 1 ≤ 604,801`** (200.2× smaller largest prime and 41.7% fewer
congruences than our 432-congruence `SystemO.lean` witness), backed by a compact **1,013-node**
(799-leaf) adaptive `CoverTree`.

## Main Results

1. `Erdos273.exists_system_O_covering_252`:
   There exists a 252-congruence `StrictCoveringSystem ℤ` whose moduli are distinct integers
   `q ≥ 3` with `2 * q + 1 ≤ 604801` and `Nat.Prime (2 * q + 1)`.
2. `Erdos273.exists_erdos273_avoiding_five_253`:
   Combining Compact System O on odd integers (`2 * q`, `2 * r + 1`) with `0 mod 2` (`p = 3`) on
   even integers yields an explicit **253-congruence** `StrictCoveringSystem ℤ` whose moduli are
   distinct integers `p - 1` with `p ≥ 3` prime, `p ≠ 5`, and **`p ≤ 604801`**.

All primality proofs (`6` base primes + `252` target primes `2 * q + 1`) and the 100% coverage
proof (`CoverTree`) are checked entirely inside Lean's kernel via `decide` / `rfl` with
zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, and zero `set_option` overrides.
-/

@[expose] public section

namespace Erdos273

/-- Balanced BST of compact half-modulus Lucas witnesses `(q, r, a, factors)` of height `O(log N)`. -/
inductive CompactWitnessTree where
  | empty : CompactWitnessTree
  | node (q r a : ℕ) (factors : List (ℕ × ℕ)) (left right : CompactWitnessTree) :
      CompactWitnessTree
  deriving Repr

namespace CompactWitnessTree

def toCongMap : CompactWitnessTree → CongMap
  | .empty => .empty
  | .node q r _ _ l rt => .node q r l.toCongMap rt.toCongMap

def size : CompactWitnessTree → ℕ
  | .empty => 0
  | .node _ _ _ _ l rt => l.size + 1 + rt.size

def checkPrimes (ps : PrimeBST) : CompactWitnessTree → Bool
  | .empty => true
  | .node q _ a factors l rt =>
      Nat.blt 2 q &&
      Nat.ble q 302400 &&
      PrattStep.check ps { p := 2 * q + 1, a := a, factors := factors } &&
      l.checkPrimes ps &&
      rt.checkPrimes ps

theorem toCongMap_length : ∀ t : CompactWitnessTree, t.toCongMap.toList.length = t.size
  | .empty => rfl
  | .node _ _ _ _ l rt => by
      simp [toCongMap, CongMap.toList, size, toCongMap_length l, toCongMap_length rt]
      omega

theorem checkPrimes_sound (ps : PrimeBST) (hps : ∀ x, ps.mem x = true → x.Prime) :
    ∀ (t : CompactWitnessTree), t.checkPrimes ps = true →
      ∀ p ∈ t.toCongMap.toList, 3 ≤ p.1 ∧ 2 * p.1 + 1 ≤ 604801 ∧ Nat.Prime (2 * p.1 + 1)
  | .empty, _, _, hp => by simp [toCongMap, CongMap.toList] at hp
  | .node q r a factors l rt, h, p, hp => by
      simp only [checkPrimes, Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨hq3, hqmax⟩, hstep⟩, hl⟩, hrt⟩
      simp only [toCongMap, CongMap.toList, List.mem_append, List.mem_singleton] at hp
      rcases hp with (hpl | rfl) | hprt
      · exact checkPrimes_sound ps hps l hl p hpl
      · have hle : q ≤ 302400 := Nat.ble_eq.mp hqmax
        exact ⟨Nat.blt_eq.mp hq3, by omega, PrattStep.isPrime ps hps _ hstep⟩
      · exact checkPrimes_sound ps hps rt hrt p hprt

end CompactWitnessTree

/-- The 6 base primes (`3, 5, 11, 7, 13, 17`) certifying all prime factors in Compact System O. -/
def compactOBasePrimes : List PrattStep :=
  [
    { p := 3, a := 2, factors := [(2, 1)] },
    { p := 5, a := 2, factors := [(2, 2)] },
    { p := 11, a := 2, factors := [(2, 1), (5, 1)] },
    { p := 7, a := 3, factors := [(2, 1), (3, 1)] },
    { p := 13, a := 2, factors := [(2, 2), (3, 1)] },
    { p := 17, a := 3, factors := [(2, 4)] }
  ]

/-- Pre-built `PrimeBST` containing `{2, 3, 5, 7, 11, 13, 17}`. -/
def compactOPrimeBST : PrimeBST :=
  ((((((PrimeBST.singleton 2).insert 3).insert 5).insert 11).insert 7).insert 13).insert 17

theorem compactO_base_ok : buildPrimeBST compactOBasePrimes = some compactOPrimeBST :=
  rfl

/-- Balanced witness subtree `compactOWitnessSubLL` (63 congruences). -/
def compactOWitnessSubLL : CompactWitnessTree :=
  .node 99 12 3 [(2, 1), (3, 2), (11, 1)]
    (.node 36 33 5 [(2, 3), (3, 2)]
      (.node 15 8 3 [(2, 1), (3, 1), (5, 1)]
        (.node 8 3 3 [(2, 4)]
          (.node 5 0 2 [(2, 1), (5, 1)]
            (.node 3 1 3 [(2, 1), (3, 1)] .empty .empty)
            (.node 6 2 2 [(2, 2), (3, 1)] .empty .empty))
          (.node 11 2 5 [(2, 1), (11, 1)]
            (.node 9 0 2 [(2, 1), (3, 2)] .empty .empty)
            (.node 14 9 2 [(2, 2), (7, 1)] .empty .empty)))
        (.node 26 13 2 [(2, 2), (13, 1)]
          (.node 20 9 6 [(2, 3), (5, 1)]
            (.node 18 6 2 [(2, 2), (3, 2)] .empty .empty)
            (.node 21 18 3 [(2, 1), (3, 1), (7, 1)] .empty .empty))
          (.node 33 30 2 [(2, 1), (3, 1), (11, 1)]
            (.node 30 11 2 [(2, 2), (3, 1), (5, 1)] .empty .empty)
            (.node 35 12 7 [(2, 1), (5, 1), (7, 1)] .empty .empty))))
      (.node 65 11 2 [(2, 1), (5, 1), (13, 1)]
        (.node 50 17 2 [(2, 2), (5, 2)]
          (.node 44 17 3 [(2, 3), (11, 1)]
            (.node 39 21 3 [(2, 1), (3, 1), (13, 1)] .empty .empty)
            (.node 48 15 5 [(2, 5), (3, 1)] .empty .empty))
          (.node 56 7 3 [(2, 4), (7, 1)]
            (.node 54 30 6 [(2, 2), (3, 3)] .empty .empty)
            (.node 63 48 3 [(2, 1), (3, 2), (7, 1)] .empty .empty)))
        (.node 81 66 2 [(2, 1), (3, 4)]
          (.node 75 32 6 [(2, 1), (3, 1), (5, 2)]
            (.node 68 9 3 [(2, 3), (17, 1)] .empty .empty)
            (.node 78 12 5 [(2, 2), (3, 1), (13, 1)] .empty .empty))
          (.node 96 0 5 [(2, 6), (3, 1)]
            (.node 90 84 2 [(2, 2), (3, 2), (5, 1)] .empty .empty)
            (.node 98 85 2 [(2, 2), (7, 2)] .empty .empty)))))
    (.node 224 103 3 [(2, 6), (7, 1)]
      (.node 176 20 3 [(2, 5), (11, 1)]
        (.node 140 77 3 [(2, 3), (5, 1), (7, 1)]
          (.node 120 119 7 [(2, 4), (3, 1), (5, 1)]
            (.node 105 33 2 [(2, 1), (3, 1), (5, 1), (7, 1)] .empty .empty)
            (.node 135 48 6 [(2, 1), (3, 3), (5, 1)] .empty .empty))
          (.node 165 126 3 [(2, 1), (3, 1), (5, 1), (11, 1)]
            (.node 156 105 10 [(2, 3), (3, 1), (13, 1)] .empty .empty)
            (.node 168 87 10 [(2, 4), (3, 1), (7, 1)] .empty .empty)))
        (.node 204 5 21 [(2, 3), (3, 1), (17, 1)]
          (.node 198 84 5 [(2, 2), (3, 2), (11, 1)]
            (.node 189 147 2 [(2, 1), (3, 3), (7, 1)] .empty .empty)
            (.node 200 87 3 [(2, 4), (5, 2)] .empty .empty))
          (.node 216 57 5 [(2, 4), (3, 3)]
            (.node 210 17 2 [(2, 2), (3, 1), (5, 1), (7, 1)] .empty .empty)
            (.node 221 220 2 [(2, 1), (13, 1), (17, 1)] .empty .empty))))
      (.node 306 89 2 [(2, 2), (3, 2), (17, 1)]
        (.node 270 102 2 [(2, 2), (3, 3), (5, 1)]
          (.node 245 57 2 [(2, 1), (5, 1), (7, 2)]
            (.node 231 99 3 [(2, 1), (3, 1), (7, 1), (11, 1)] .empty .empty)
            (.node 260 37 3 [(2, 3), (5, 1), (13, 1)] .empty .empty))
          (.node 288 48 5 [(2, 6), (3, 2)]
            (.node 273 204 2 [(2, 1), (3, 1), (7, 1), (13, 1)] .empty .empty)
            (.node 300 137 7 [(2, 3), (3, 1), (5, 2)] .empty .empty)))
        (.node 330 6 2 [(2, 2), (3, 1), (5, 1), (11, 1)]
          (.node 315 192 3 [(2, 1), (3, 2), (5, 1), (7, 1)]
            (.node 308 169 3 [(2, 3), (7, 1), (11, 1)] .empty .empty)
            (.node 320 297 3 [(2, 7), (5, 1)] .empty .empty))
          (.node 350 197 2 [(2, 2), (5, 2), (7, 1)]
            (.node 336 183 5 [(2, 5), (3, 1), (7, 1)] .empty .empty)
            (.node 378 282 2 [(2, 2), (3, 3), (7, 1)] .empty .empty)))))

/-- Balanced witness subtree `compactOWitnessSubLR` (62 congruences). -/
def compactOWitnessSubLR : CompactWitnessTree :=
  .node 1056 264 5 [(2, 6), (3, 1), (11, 1)]
    (.node 648 381 10 [(2, 4), (3, 4)]
      (.node 504 309 11 [(2, 4), (3, 2), (7, 1)]
        (.node 455 267 17 [(2, 1), (5, 1), (7, 1), (13, 1)]
          (.node 440 416 3 [(2, 4), (5, 1), (11, 1)]
            (.node 429 252 2 [(2, 1), (3, 1), (11, 1), (13, 1)] .empty .empty)
            (.node 441 399 2 [(2, 1), (3, 2), (7, 2)] .empty .empty))
          (.node 476 109 3 [(2, 3), (7, 1), (17, 1)]
            (.node 468 201 5 [(2, 3), (3, 2), (13, 1)] .empty .empty)
            (.node 495 201 6 [(2, 1), (3, 2), (5, 1), (11, 1)] .empty .empty)))
        (.node 576 485 5 [(2, 7), (3, 2)]
          (.node 525 272 7 [(2, 1), (3, 1), (5, 2), (7, 1)]
            (.node 510 17 10 [(2, 2), (3, 1), (5, 1), (17, 1)] .empty .empty)
            (.node 546 120 5 [(2, 2), (3, 1), (7, 1), (13, 1)] .empty .empty))
          (.node 600 527 11 [(2, 4), (3, 1), (5, 2)]
            (.node 585 561 2 [(2, 1), (3, 2), (5, 1), (13, 1)] .empty .empty)
            (.node 624 569 7 [(2, 5), (3, 1), (13, 1)] .empty .empty))))
      (.node 810 651 2 [(2, 2), (3, 4), (5, 1)]
        (.node 704 407 3 [(2, 7), (11, 1)]
          (.node 660 381 13 [(2, 3), (3, 1), (5, 1), (11, 1)]
            (.node 650 277 2 [(2, 2), (5, 2), (13, 1)] .empty .empty)
            (.node 680 657 3 [(2, 4), (5, 1), (17, 1)] .empty .empty))
          (.node 735 126 6 [(2, 1), (3, 1), (5, 1), (7, 2)]
            (.node 714 263 6 [(2, 2), (3, 1), (7, 1), (17, 1)] .empty .empty)
            (.node 800 77 3 [(2, 6), (5, 2)] .empty .empty)))
        (.node 975 302 3 [(2, 1), (3, 1), (5, 2), (13, 1)]
          (.node 900 677 11 [(2, 3), (3, 2), (5, 2)]
            (.node 891 444 10 [(2, 1), (3, 4), (11, 1)] .empty .empty)
            (.node 936 129 10 [(2, 4), (3, 2), (13, 1)] .empty .empty))
          (.node 1008 951 5 [(2, 5), (3, 2), (7, 1)]
            (.node 1001 36 5 [(2, 1), (7, 1), (11, 1), (13, 1)] .empty .empty)
            (.node 1040 457 3 [(2, 5), (5, 1), (13, 1)] .empty .empty)))))
    (.node 1430 846 2 [(2, 2), (5, 1), (11, 1), (13, 1)]
      (.node 1274 337 2 [(2, 2), (7, 2), (13, 1)]
        (.node 1170 786 7 [(2, 2), (3, 2), (5, 1), (13, 1)]
          (.node 1134 498 2 [(2, 2), (3, 4), (7, 1)]
            (.node 1080 813 23 [(2, 4), (3, 3), (5, 1)] .empty .empty)
            (.node 1155 516 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)] .empty .empty))
          (.node 1190 1117 3 [(2, 2), (5, 1), (7, 1), (17, 1)]
            (.node 1188 669 5 [(2, 3), (3, 3), (11, 1)] .empty .empty)
            (.node 1260 318 17 [(2, 3), (3, 2), (5, 1), (7, 1)] .empty .empty)))
        (.node 1344 1335 19 [(2, 7), (3, 1), (7, 1)]
          (.node 1296 120 7 [(2, 5), (3, 4)]
            (.node 1275 227 6 [(2, 1), (3, 1), (5, 2), (17, 1)] .empty .empty)
            (.node 1323 21 3 [(2, 1), (3, 3), (7, 2)] .empty .empty))
          (.node 1400 1047 3 [(2, 4), (5, 2), (7, 1)]
            (.node 1365 906 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)] .empty .empty)
            (.node 1428 137 11 [(2, 3), (3, 1), (7, 1), (17, 1)] .empty .empty))))
      (.node 1716 285 5 [(2, 3), (3, 1), (11, 1), (13, 1)]
        (.node 1568 505 3 [(2, 6), (7, 2)]
          (.node 1530 287 6 [(2, 2), (3, 2), (5, 1), (17, 1)]
            (.node 1485 1236 10 [(2, 1), (3, 3), (5, 1), (11, 1)] .empty .empty)
            (.node 1560 1097 7 [(2, 4), (3, 1), (5, 1), (13, 1)] .empty .empty))
          (.node 1650 726 6 [(2, 2), (3, 1), (5, 2), (11, 1)]
            (.node 1584 1164 7 [(2, 5), (3, 2), (11, 1)] .empty .empty)
            (.node 1680 999 22 [(2, 5), (3, 1), (5, 1), (7, 1)] .empty .empty)))
        (.node 1848 1065 5 [(2, 4), (3, 1), (7, 1), (11, 1)]
          (.node 1755 1281 7 [(2, 1), (3, 3), (5, 1), (13, 1)]
            (.node 1728 197 7 [(2, 7), (3, 3)] .empty .empty)
            (.node 1764 1533 17 [(2, 3), (3, 2), (7, 2)] .empty .empty))
          (.node 2025 606 10 [(2, 1), (3, 4), (5, 2)]
            (.node 1925 1111 2 [(2, 1), (5, 2), (7, 1), (11, 1)] .empty .empty)
            (.empty)))))

/-- Balanced witness subtree `compactOWitnessSubRL` (62 congruences). -/
def compactOWitnessSubRL : CompactWitnessTree :=
  .node 4290 2496 6 [(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]
    (.node 3168 1848 10 [(2, 6), (3, 2), (11, 1)]
      (.node 2550 377 6 [(2, 2), (3, 1), (5, 2), (17, 1)]
        (.node 2310 2166 2 [(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]
          (.node 2210 727 3 [(2, 2), (5, 1), (13, 1), (17, 1)]
            (.node 2100 1397 11 [(2, 3), (3, 1), (5, 2), (7, 1)] .empty .empty)
            (.node 2240 1597 3 [(2, 7), (5, 1), (7, 1)] .empty .empty))
          (.node 2475 2046 6 [(2, 1), (3, 2), (5, 2), (11, 1)]
            (.node 2400 1877 7 [(2, 6), (3, 1), (5, 2)] .empty .empty)
            (.node 2496 857 5 [(2, 7), (3, 1), (13, 1)] .empty .empty)))
        (.node 2940 2541 31 [(2, 3), (3, 1), (5, 1), (7, 2)]
          (.node 2720 537 3 [(2, 6), (5, 1), (17, 1)]
            (.node 2640 1626 7 [(2, 5), (3, 1), (5, 1), (11, 1)] .empty .empty)
            (.node 2925 827 2 [(2, 1), (3, 2), (5, 2), (13, 1)] .empty .empty))
          (.node 3060 2717 7 [(2, 3), (3, 2), (5, 1), (17, 1)]
            (.node 3003 1422 3 [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)] .empty .empty)
            (.node 3150 1427 10 [(2, 2), (3, 2), (5, 2), (7, 1)] .empty .empty))))
      (.node 3780 633 13 [(2, 3), (3, 3), (5, 1), (7, 1)]
        (.node 3528 2129 5 [(2, 4), (3, 2), (7, 2)]
          (.node 3240 2541 7 [(2, 4), (3, 4), (5, 1)]
            (.node 3234 2793 2 [(2, 2), (3, 1), (7, 2), (11, 1)] .empty .empty)
            (.node 3276 1317 10 [(2, 3), (3, 2), (7, 1), (13, 1)] .empty .empty))
          (.node 3675 1352 6 [(2, 1), (3, 1), (5, 2), (7, 2)]
            (.node 3564 2550 7 [(2, 3), (3, 4), (11, 1)] .empty .empty)
            (.node 3696 999 5 [(2, 5), (3, 1), (7, 1), (11, 1)] .empty .empty)))
        (.node 4050 3077 6 [(2, 2), (3, 4), (5, 2)]
          (.node 3920 897 12 [(2, 5), (5, 1), (7, 2)]
            (.node 3861 3585 3 [(2, 1), (3, 3), (11, 1), (13, 1)] .empty .empty)
            (.node 4004 2493 3 [(2, 3), (7, 1), (11, 1), (13, 1)] .empty .empty))
          (.node 4095 1641 17 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]
            (.node 4080 2897 7 [(2, 5), (3, 1), (5, 1), (17, 1)] .empty .empty)
            (.node 4158 3900 6 [(2, 2), (3, 3), (7, 1), (11, 1)] .empty .empty)))))
    (.node 6120 4337 7 [(2, 4), (3, 2), (5, 1), (17, 1)]
      (.node 4928 215 5 [(2, 7), (7, 1), (11, 1)]
        (.node 4620 1461 13 [(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]
          (.node 4368 2577 5 [(2, 5), (3, 1), (7, 1), (13, 1)]
            (.node 4320 2177 17 [(2, 6), (3, 3), (5, 1)] .empty .empty)
            (.node 4410 3171 2 [(2, 2), (3, 2), (5, 1), (7, 2)] .empty .empty))
          (.node 4800 3977 13 [(2, 7), (3, 1), (5, 2)]
            (.node 4760 1257 3 [(2, 4), (5, 1), (7, 1), (17, 1)] .empty .empty)
            (.node 4914 4656 10 [(2, 2), (3, 3), (7, 1), (13, 1)] .empty .empty)))
        (.node 5390 2156 10 [(2, 2), (5, 1), (7, 2), (11, 1)]
          (.node 5096 5041 3 [(2, 4), (7, 2), (13, 1)]
            (.node 4950 1551 2 [(2, 2), (3, 2), (5, 2), (11, 1)] .empty .empty)
            (.node 5265 1416 3 [(2, 1), (3, 4), (5, 1), (13, 1)] .empty .empty))
          (.node 5775 66 7 [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]
            (.node 5733 5531 5 [(2, 1), (3, 2), (7, 2), (13, 1)] .empty .empty)
            (.node 5850 2177 6 [(2, 2), (3, 2), (5, 2), (13, 1)] .empty .empty))))
      (.node 7644 4649 11 [(2, 3), (3, 1), (7, 2), (13, 1)]
        (.node 7200 1277 11 [(2, 6), (3, 2), (5, 2)]
          (.node 6720 2717 11 [(2, 7), (3, 1), (5, 1), (7, 1)]
            (.node 6300 977 11 [(2, 3), (3, 2), (5, 2), (7, 1)] .empty .empty)
            (.node 7140 557 19 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)] .empty .empty))
          (.node 7425 3531 2 [(2, 1), (3, 3), (5, 2), (11, 1)]
            (.node 7280 2017 6 [(2, 5), (5, 1), (7, 1), (13, 1)] .empty .empty)
            (.node 7560 3468 11 [(2, 4), (3, 3), (5, 1), (7, 1)] .empty .empty)))
        (.node 8316 2766 15 [(2, 3), (3, 3), (7, 1), (11, 1)]
          (.node 7800 4577 23 [(2, 4), (3, 1), (5, 2), (13, 1)]
            (.node 7700 2816 6 [(2, 3), (5, 2), (7, 1), (11, 1)] .empty .empty)
            (.node 8190 381 2 [(2, 2), (3, 2), (5, 1), (7, 1), (13, 1)] .empty .empty))
          (.node 8775 2402 3 [(2, 1), (3, 3), (5, 2), (13, 1)]
            (.node 8568 3905 5 [(2, 4), (3, 2), (7, 1), (17, 1)] .empty .empty)
            (.empty)))))

/-- Balanced witness subtree `compactOWitnessSubRR` (62 congruences). -/
def compactOWitnessSubRR : CompactWitnessTree :=
  .node 18018 8814 2 [(2, 2), (3, 2), (7, 1), (11, 1), (13, 1)]
    (.node 12870 4476 6 [(2, 2), (3, 2), (5, 1), (11, 1), (13, 1)]
      (.node 10560 4686 19 [(2, 7), (3, 1), (5, 1), (11, 1)]
        (.node 10010 3376 3 [(2, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
          (.node 9504 2046 23 [(2, 6), (3, 3), (11, 1)]
            (.node 9240 3351 13 [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)] .empty .empty)
            (.node 9900 561 13 [(2, 3), (3, 2), (5, 2), (11, 1)] .empty .empty))
          (.node 10296 2865 5 [(2, 4), (3, 2), (11, 1), (13, 1)]
            (.node 10080 6711 13 [(2, 6), (3, 2), (5, 1), (7, 1)] .empty .empty)
            (.node 10530 1011 7 [(2, 2), (3, 4), (5, 1), (13, 1)] .empty .empty)))
        (.node 11583 2874 3 [(2, 1), (3, 4), (11, 1), (13, 1)]
          (.node 10920 1233 11 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]
            (.node 10800 9377 7 [(2, 5), (3, 3), (5, 2)] .empty .empty)
            (.node 11025 336 3 [(2, 1), (3, 2), (5, 2), (7, 2)] .empty .empty))
          (.node 12240 9377 11 [(2, 5), (3, 2), (5, 1), (17, 1)]
            (.node 11880 966 7 [(2, 4), (3, 3), (5, 1), (11, 1)] .empty .empty)
            (.node 12285 9003 7 [(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)] .empty .empty))))
      (.node 15470 12167 2 [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)]
        (.node 14144 7929 6 [(2, 7), (13, 1), (17, 1)]
          (.node 13475 1386 7 [(2, 1), (5, 2), (7, 2), (11, 1)]
            (.node 13104 9129 11 [(2, 5), (3, 2), (7, 1), (13, 1)] .empty .empty)
            (.node 14040 7113 19 [(2, 4), (3, 3), (5, 1), (13, 1)] .empty .empty))
          (.node 14784 8727 17 [(2, 7), (3, 1), (7, 1), (11, 1)]
            (.node 14175 9827 6 [(2, 1), (3, 4), (5, 2), (7, 1)] .empty .empty)
            (.node 15120 13386 11 [(2, 5), (3, 3), (5, 1), (7, 1)] .empty .empty)))
        (.node 16800 10277 29 [(2, 6), (3, 1), (5, 2), (7, 1)]
          (.node 16200 377 7 [(2, 4), (3, 4), (5, 2)]
            (.node 16170 8316 2 [(2, 2), (3, 1), (5, 1), (7, 2), (11, 1)] .empty .empty)
            (.node 16575 13727 3 [(2, 1), (3, 1), (5, 2), (13, 1), (17, 1)] .empty .empty))
          (.node 17600 13486 3 [(2, 7), (5, 2), (11, 1)]
            (.node 17325 9966 2 [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1)] .empty .empty)
            (.node 17640 3137 23 [(2, 4), (3, 2), (5, 1), (7, 2)] .empty .empty)))))
    (.node 46800 21977 22 [(2, 5), (3, 2), (5, 2), (13, 1)]
      (.node 27300 18677 22 [(2, 3), (3, 1), (5, 2), (7, 1), (13, 1)]
        (.node 22680 22368 11 [(2, 4), (3, 4), (5, 1), (7, 1)]
          (.node 19656 5412 10 [(2, 4), (3, 3), (7, 1), (13, 1)]
            (.node 19305 5961 3 [(2, 1), (3, 3), (5, 1), (11, 1), (13, 1)] .empty .empty)
            (.node 21600 12977 23 [(2, 6), (3, 3), (5, 2)] .empty .empty))
          (.node 24024 5769 17 [(2, 4), (3, 1), (7, 1), (11, 1), (13, 1)]
            (.node 23760 18786 17 [(2, 5), (3, 3), (5, 1), (11, 1)] .empty .empty)
            (.node 25740 1461 17 [(2, 3), (3, 2), (5, 1), (11, 1), (13, 1)] .empty .empty)))
        (.node 33264 18678 19 [(2, 5), (3, 3), (7, 1), (11, 1)]
          (.node 28350 15186 2 [(2, 2), (3, 4), (5, 2), (7, 1)]
            (.node 27720 7113 38 [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)] .empty .empty)
            (.node 32760 57 17 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1)] .empty .empty))
          (.node 40950 38177 2 [(2, 2), (3, 2), (5, 2), (7, 1), (13, 1)]
            (.node 36036 498 5 [(2, 3), (3, 2), (7, 1), (11, 1), (13, 1)] .empty .empty)
            (.node 46200 29766 34 [(2, 4), (3, 1), (5, 2), (7, 1), (11, 1)] .empty .empty))))
      (.node 75600 31877 17 [(2, 5), (3, 3), (5, 2), (7, 1)]
        (.node 54054 50394 2 [(2, 2), (3, 3), (7, 1), (11, 1), (13, 1)]
          (.node 50400 3077 11 [(2, 6), (3, 2), (5, 2), (7, 1)]
            (.node 49896 6924 5 [(2, 4), (3, 4), (7, 1), (11, 1)] .empty .empty)
            (.node 51975 19866 6 [(2, 1), (3, 3), (5, 2), (7, 1), (11, 1)] .empty .empty))
          (.node 57915 55443 12 [(2, 1), (3, 4), (5, 1), (11, 1), (13, 1)]
            (.node 55440 15906 69 [(2, 5), (3, 2), (5, 1), (7, 1), (11, 1)] .empty .empty)
            (.node 59400 22836 17 [(2, 4), (3, 3), (5, 2), (11, 1)] .empty .empty)))
        (.node 207900 97086 31 [(2, 3), (3, 3), (5, 2), (7, 1), (11, 1)]
          (.node 115830 90192 6 [(2, 2), (3, 4), (5, 1), (11, 1), (13, 1)]
            (.node 90090 51996 6 [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)] .empty .empty)
            (.node 135135 10416 7 [(2, 1), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)] .empty .empty))
          (.node 302400 132677 11 [(2, 7), (3, 3), (5, 2), (7, 1)]
            (.node 270270 242076 14 [(2, 2), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)] .empty .empty)
            (.empty)))))

/-- Complete height-8 balanced BST of all 252 Compact System O witnesses (`3 ≤ q ≤ 302400`). -/
def compactOWitnessTree : CompactWitnessTree :=
  .node 2079 120 3 [(2, 1), (3, 3), (7, 1), (11, 1)]
    (.node 405 336 3 [(2, 1), (3, 4), (5, 1)]
      compactOWitnessSubLL compactOWitnessSubLR)
    (.node 8840 7617 3 [(2, 4), (5, 1), (13, 1), (17, 1)]
      compactOWitnessSubRL compactOWitnessSubRR)

/-- Balanced BST `CongMap` of all 252 `(q, r)` congruences in Compact System O. -/
def compactOCongMap : CongMap :=
  compactOWitnessTree.toCongMap

theorem compactO_primes_ll_ok : compactOWitnessSubLL.checkPrimes compactOPrimeBST = true := by
  decide

theorem compactO_primes_lr_ok : compactOWitnessSubLR.checkPrimes compactOPrimeBST = true := by
  decide

theorem compactO_primes_rl_ok : compactOWitnessSubRL.checkPrimes compactOPrimeBST = true := by
  decide

theorem compactO_primes_rr_ok : compactOWitnessSubRR.checkPrimes compactOPrimeBST = true := by
  decide

theorem compactO_primes_ok : compactOWitnessTree.checkPrimes compactOPrimeBST = true := by
  simp only [compactOWitnessTree, CompactWitnessTree.checkPrimes,
    compactO_primes_ll_ok, compactO_primes_lr_ok,
    compactO_primes_rl_ok, compactO_primes_rr_ok, Bool.and_true]
  decide

theorem compactO_bst_ok : compactOCongMap.checkBST none none = true := by
  decide

theorem compactO_size_ok : compactOWitnessTree.size = 252 :=
  rfl

/-- Complete 1,013-node (799-leaf) adaptive `CoverTree` covering all of `ℤ` using
Compact System O, factored into subtrees of ≤ 200 nodes. -/

def compactOTree_0_0_0 : CoverTree :=
  .leaf 9 0

def compactOTree_0_0_1 : CoverTree :=
  .leaf 18 6

def compactOTree_0_0_2_0 : CoverTree :=
  .split [
    .split [
      .leaf 35 12,
      .leaf 5 0,
      .leaf 105 33,
      .split [
        .leaf 405 336,
        .split [
          .split [.leaf 1925 1111, .leaf 2025 606, .leaf 1650 726, .leaf 2475 2046, .leaf 17325 9966],
          .leaf 165 126,
          .leaf 1155 516,
          .leaf 891 444,
          .split [
            .split [
              .split [.leaf 176 20, .leaf 1584 1164],
              .leaf 440 416
            ],
            .leaf 3564 2550
          ],
          .leaf 495 201,
          .leaf 33 30,
          .leaf 11 2,
          .leaf 198 84,
          .leaf 99 12,
          .leaf 330 6
        ],
        .leaf 81 66
      ],
      .leaf 90 84
    ],
    .split [
      .split [
        .leaf 81 66,
        .leaf 405 336,
        .split [
          .leaf 198 84,
          .leaf 99 12,
          .leaf 330 6,
          .split [.leaf 2025 606, .leaf 1650 726, .leaf 2475 2046, .leaf 5775 66, .leaf 28350 15186],
          .leaf 165 126,
          .leaf 2310 2166,
          .leaf 891 444,
          .split [
            .split [
              .leaf 440 416,
              .split [.leaf 176 20, .leaf 1584 1164]
            ],
            .leaf 3564 2550
          ],
          .leaf 495 201,
          .leaf 33 30,
          .leaf 11 2
        ]
      ],
      .leaf 90 84,
      .leaf 315 192,
      .leaf 5 0,
      .split [
        .leaf 1260 318,
        .split [
          .leaf 7560 3468,
          .split [
            .split [
              .split [.leaf 288 48, .leaf 96 0],
              .leaf 1296 120
            ],
            .leaf 81 66,
            .leaf 22680 22368
          ]
        ]
      ]
    ],
    .split [
      .split [
        .leaf 2079 120,
        .leaf 231 99,
        .leaf 99 12,
        .leaf 11 2,
        .split [
          .leaf 495 201,
          .leaf 5 0,
          .leaf 90 84,
          .split [
            .leaf 1001 36,
            .leaf 54054 50394,
            .leaf 4914 4656,
            .leaf 57915 55443,
            .leaf 12285 9003,
            .leaf 546 120,
            .leaf 78 12,
            .leaf 39 21,
            .split [
              .leaf 36036 498,
              .split [
                .split [
                  .leaf 1296 120,
                  .split [.leaf 288 48, .leaf 96 0]
                ],
                .leaf 19656 5412
              ]
            ],
            .leaf 18018 8814,
            .leaf 273 204,
            .leaf 3003 1422,
            .leaf 11583 2874
          ],
          .split [
            .split [
              .split [
                .split [
                  .leaf 1296 120,
                  .split [.leaf 96 0, .leaf 288 48]
                ],
                .leaf 19656 5412
              ],
              .leaf 36036 498
            ],
            .leaf 18018 8814,
            .leaf 273 204,
            .leaf 3003 1422,
            .leaf 11583 2874,
            .leaf 1001 36,
            .leaf 54054 50394,
            .leaf 4914 4656,
            .leaf 115830 90192,
            .leaf 455 267,
            .leaf 546 120,
            .leaf 78 12,
            .leaf 39 21
          ]
        ],
        .leaf 891 444,
        .split [
          .split [
            .leaf 49896 6924,
            .split [
              .split [.leaf 96 0, .leaf 288 48],
              .leaf 1296 120
            ]
          ],
          .leaf 8316 2766
        ],
        .leaf 4158 3900,
        .leaf 198 84,
        .leaf 33 30,
        .split [
          .split [
            .split [.leaf 176 20, .leaf 1584 1164],
            .split [
              .leaf 1296 120,
              .split [.leaf 96 0, .leaf 288 48]
            ]
          ],
          .leaf 3564 2550
        ]
      ],
      .leaf 1134 498,
      .leaf 81 66
    ],
    .leaf 63 48,
    .leaf 21 18,
    .leaf 378 282,
    .leaf 189 147
  ]

def compactOTree_0_0_2_1 : CoverTree :=
  .leaf 54 30

def compactOTree_0_0_2_2 : CoverTree :=
  .split [
    .leaf 135 48,
    .leaf 270 102,
    .split [
      .leaf 11 2,
      .leaf 33 30,
      .leaf 495 201,
      .split [
        .split [
          .leaf 11880 966,
          .split [.leaf 2640 1626, .leaf 23760 18786]
        ],
        .split [
          .leaf 440 416,
          .split [.leaf 176 20, .leaf 1584 1164]
        ]
      ],
      .leaf 1485 1236,
      .split [
        .split [
          .leaf 65 11,
          .leaf 1430 846,
          .leaf 12870 4476,
          .leaf 19305 5961,
          .leaf 3861 3585,
          .leaf 4290 2496,
          .leaf 546 120,
          .leaf 1170 786,
          .leaf 273 204,
          .leaf 78 12,
          .leaf 585 561,
          .leaf 429 252,
          .leaf 39 21
        ],
        .leaf 2310 2166,
        .leaf 1155 516,
        .split [
          .leaf 135135 10416,
          .leaf 1170 786,
          .leaf 90090 51996,
          .leaf 78 12,
          .leaf 585 561,
          .leaf 429 252,
          .leaf 39 21,
          .leaf 65 11,
          .leaf 1430 846,
          .leaf 12870 4476,
          .leaf 19305 5961,
          .leaf 3861 3585,
          .leaf 4290 2496
        ],
        .split [
          .leaf 10010 3376,
          .leaf 78 12,
          .leaf 585 561,
          .leaf 429 252,
          .leaf 39 21,
          .leaf 65 11,
          .leaf 1430 846,
          .leaf 12870 4476,
          .leaf 19305 5961,
          .leaf 3861 3585,
          .leaf 4290 2496,
          .leaf 270270 242076,
          .leaf 1170 786
        ],
        .leaf 21 18,
        .leaf 63 48
      ],
      .leaf 165 126,
      .split [
        .leaf 2475 2046,
        .split [
          .leaf 21 18,
          .leaf 51975 19866,
          .leaf 5775 66,
          .leaf 63 48,
          .split [
            .leaf 7700 2816,
            .split [
              .leaf 46200 29766,
              .split [.leaf 15120 13386, .leaf 55440 15906]
            ]
          ],
          .leaf 17325 9966,
          .leaf 231 99
        ],
        .split [
          .leaf 63 48,
          .split [
            .split [
              .leaf 59400 22836,
              .split [
                .split [.leaf 288 48, .leaf 96 0],
                .split [.leaf 1056 264, .leaf 3168 1848]
              ]
            ],
            .split [
              .split [.leaf 55440 15906, .leaf 15120 13386],
              .split [
                .split [
                  .leaf 9504 2046,
                  .split [.leaf 10560 4686, .leaf 17600 13486]
                ],
                .leaf 33264 18678
              ]
            ]
          ],
          .leaf 1925 1111,
          .leaf 231 99,
          .leaf 21 18,
          .split [
            .leaf 13475 1386,
            .leaf 16170 8316,
            .leaf 441 399,
            .leaf 735 126,
            .leaf 5390 2156,
            .leaf 1323 21,
            .leaf 11025 336
          ],
          .split [
            .leaf 207900 97086,
            .split [
              .leaf 59400 22836,
              .split [
                .split [.leaf 1056 264, .leaf 3168 1848],
                .split [.leaf 96 0, .leaf 288 48]
              ]
            ]
          ]
        ],
        .leaf 7425 3531,
        .leaf 1650 726
      ],
      .leaf 330 6,
      .leaf 99 12,
      .leaf 198 84
    ],
    .leaf 5 0,
    .leaf 90 84
  ]

def compactOTree_0_0_2 : CoverTree :=
  .split [compactOTree_0_0_2_0, compactOTree_0_0_2_1, compactOTree_0_0_2_2]

def compactOTree_0_0 : CoverTree :=
  .split [compactOTree_0_0_0, compactOTree_0_0_1, compactOTree_0_0_2]

def compactOTree_0_1_0 : CoverTree :=
  .split [
    .leaf 8 3,
    .split [
      .leaf 48 15,
      .split [
        .leaf 21 18,
        .leaf 168 87,
        .leaf 14 9,
        .leaf 336 183,
        .leaf 56 7,
        .split [.leaf 9 0, .leaf 63 48, .leaf 1008 951],
        .split [
          .leaf 224 103,
          .split [
            .leaf 105 33,
            .leaf 5 0,
            .leaf 35 12,
            .leaf 1680 999,
            .split [
              .split [
                .split [
                  .leaf 9240 3351,
                  .leaf 14784 8727,
                  .leaf 99 12,
                  .leaf 3696 999,
                  .leaf 4928 215,
                  .leaf 495 201,
                  .leaf 704 407,
                  .leaf 33 30,
                  .leaf 165 126,
                  .leaf 11 2,
                  .leaf 1155 516
                ],
                .leaf 1344 1335
              ],
              .leaf 10080 6711,
              .leaf 9 0
            ]
          ]
        ]
      ]
    ]
  ]

def compactOTree_0_1_1_0 : CoverTree :=
  .leaf 9 0

def compactOTree_0_1_1_1_0_0 : CoverTree :=
  .split [
    .split [
      .leaf 1323 21,
      .leaf 735 126,
      .leaf 4410 3171,
      .leaf 2940 2541,
      .split [
        .leaf 165 126,
        .leaf 3234 2793,
        .leaf 1485 1236,
        .leaf 1188 669,
        .leaf 495 201,
        .leaf 33 30,
        .leaf 11 2,
        .leaf 660 381,
        .leaf 99 12,
        .leaf 44 17,
        .split [.leaf 51975 19866, .leaf 4950 1551, .leaf 9900 561, .leaf 2475 2046, .leaf 7425 3531]
      ],
      .leaf 441 399,
      .leaf 1764 1533
    ],
    .leaf 189 147,
    .split [
      .split [.leaf 3240 2541, .leaf 648 381, .leaf 810 651],
      .leaf 216 57
    ]
  ]

def compactOTree_0_1_1_1_0_1 : CoverTree :=
  .split [
    .leaf 495 201,
    .leaf 4620 1461,
    .split [
      .leaf 1485 1236,
      .split [
        .split [.leaf 648 381, .leaf 3240 2541, .leaf 810 651],
        .leaf 216 57
      ],
      .split [.leaf 81 66, .leaf 405 336, .leaf 891 444]
    ],
    .leaf 1155 516,
    .leaf 165 126,
    .split [
      .leaf 4950 1551,
      .leaf 1925 1111,
      .leaf 2475 2046,
      .split [
        .leaf 7425 3531,
        .split [.leaf 405 336, .leaf 81 66, .leaf 2025 606],
        .split [
          .leaf 216 57,
          .split [.leaf 3240 2541, .leaf 648 381, .leaf 810 651]
        ]
      ],
      .leaf 17325 9966
    ],
    .leaf 44 17,
    .leaf 99 12,
    .leaf 660 381,
    .leaf 11 2,
    .leaf 33 30
  ]

def compactOTree_0_1_1_1_0_2 : CoverTree :=
  .split [
    .leaf 660 381,
    .leaf 11 2,
    .leaf 33 30,
    .leaf 495 201,
    .split [
      .leaf 1188 669,
      .split [
        .leaf 216 57,
        .split [.leaf 3240 2541, .leaf 810 651, .leaf 648 381]
      ],
      .split [
        .leaf 405 336,
        .split [
          .leaf 10530 1011,
          .leaf 585 561,
          .leaf 1755 1281,
          .leaf 5265 1416,
          .leaf 8190 381,
          .leaf 1365 906,
          .leaf 156 105,
          .leaf 468 201,
          .leaf 65 11,
          .leaf 4095 1641,
          .leaf 39 21,
          .leaf 26 13,
          .leaf 25740 1461
        ],
        .leaf 81 66
      ]
    ],
    .split [
      .split [.leaf 891 444, .leaf 81 66, .leaf 405 336],
      .leaf 1485 1236,
      .split [
        .leaf 216 57,
        .split [.leaf 810 651, .leaf 648 381, .leaf 3240 2541]
      ]
    ],
    .split [
      .leaf 65 11,
      .leaf 26 13,
      .leaf 585 561,
      .leaf 8190 381,
      .leaf 468 201,
      .leaf 39 21,
      .split [
        .split [
          .split [.leaf 648 381, .leaf 3240 2541, .leaf 810 651],
          .leaf 216 57
        ],
        .split [.leaf 405 336, .leaf 10530 1011, .leaf 81 66],
        .leaf 3861 3585
      ],
      .leaf 1716 285,
      .leaf 156 105,
      .leaf 4095 1641,
      .leaf 429 252,
      .split [
        .leaf 19305 5961,
        .split [
          .split [.leaf 648 381, .leaf 3240 2541, .leaf 810 651],
          .leaf 216 57
        ],
        .leaf 1755 1281
      ],
      .leaf 1365 906
    ],
    .leaf 165 126,
    .split [
      .leaf 9900 561,
      .leaf 2475 2046,
      .split [
        .split [
          .split [.leaf 3240 2541, .leaf 648 381, .leaf 810 651],
          .leaf 216 57
        ],
        .leaf 7425 3531,
        .split [.leaf 2025 606, .leaf 405 336, .leaf 81 66]
      ],
      .leaf 5775 66,
      .leaf 4950 1551
    ],
    .leaf 44 17,
    .leaf 99 12
  ]

def compactOTree_0_1_1_1_0_3 : CoverTree :=
  .split [
    .split [
      .split [
        .leaf 231 99,
        .leaf 495 201,
        .leaf 44 17,
        .leaf 1188 669,
        .leaf 99 12,
        .leaf 308 169,
        .leaf 660 381,
        .split [
          .leaf 936 129,
          .leaf 65 11,
          .leaf 3861 3585,
          .leaf 273 204,
          .leaf 39 21,
          .leaf 19305 5961,
          .leaf 468 201,
          .leaf 429 252,
          .leaf 3276 1317,
          .split [.leaf 4368 2577, .leaf 13104 9129],
          .leaf 585 561,
          .leaf 156 105,
          .leaf 26 13
        ],
        .leaf 11 2,
        .leaf 165 126,
        .leaf 33 30
      ],
      .leaf 216 57,
      .split [
        .leaf 405 336,
        .split [
          .leaf 165 126,
          .leaf 495 201,
          .leaf 99 12,
          .leaf 2079 120,
          .leaf 33 30,
          .leaf 44 17,
          .leaf 308 169,
          .leaf 11 2,
          .leaf 231 99,
          .leaf 1848 1065,
          .leaf 660 381
        ],
        .leaf 81 66
      ]
    ],
    .leaf 504 309
  ]

def compactOTree_0_1_1_1_0_4 : CoverTree :=
  .leaf 63 48

def compactOTree_0_1_1_1_0_5 : CoverTree :=
  .leaf 21 18

def compactOTree_0_1_1_1_0_6 : CoverTree :=
  .leaf 14 9

def compactOTree_0_1_1_1_0 : CoverTree :=
  .split [compactOTree_0_1_1_1_0_0, compactOTree_0_1_1_1_0_1, compactOTree_0_1_1_1_0_2, compactOTree_0_1_1_1_0_3, compactOTree_0_1_1_1_0_4, compactOTree_0_1_1_1_0_5, compactOTree_0_1_1_1_0_6]

def compactOTree_0_1_1_1_1 : CoverTree :=
  .split [
    .split [
      .split [
        .leaf 32760 57,
        .split [.leaf 4368 2577, .leaf 13104 9129],
        .leaf 156 105,
        .leaf 936 129,
        .split [
          .leaf 44 17,
          .leaf 33 30,
          .split [.leaf 216 57, .leaf 3861 3585, .leaf 2079 120],
          .leaf 99 12,
          .leaf 1001 36,
          .leaf 24024 5769,
          .leaf 4004 2493,
          .leaf 1848 1065,
          .leaf 231 99,
          .leaf 11 2,
          .leaf 308 169
        ],
        .leaf 39 21,
        .leaf 468 201,
        .leaf 3276 1317,
        .split [.leaf 1040 457, .leaf 7280 2017],
        .leaf 26 13,
        .leaf 260 37,
        .leaf 273 204,
        .leaf 455 267
      ],
      .leaf 504 309
    ],
    .leaf 63 48,
    .leaf 21 18,
    .leaf 14 9,
    .leaf 140 77,
    .leaf 35 12,
    .leaf 315 192
  ]

def compactOTree_0_1_1_1_2 : CoverTree :=
  .split [
    .split [
      .leaf 14 9,
      .leaf 3780 633,
      .leaf 21 18,
      .leaf 105 33,
      .leaf 63 48,
      .leaf 189 147,
      .split [
        .leaf 504 309,
        .split [
          .leaf 27720 7113,
          .leaf 2079 120,
          .leaf 11 2,
          .split [
            .leaf 24024 5769,
            .leaf 273 204,
            .leaf 39 21,
            .leaf 12285 9003,
            .leaf 468 201,
            .leaf 10296 2865,
            .leaf 3276 1317,
            .split [.leaf 13104 9129, .leaf 4368 2577],
            .leaf 14040 7113,
            .leaf 156 105,
            .leaf 26 13,
            .leaf 936 129,
            .leaf 10920 1233
          ],
          .leaf 33 30,
          .leaf 231 99,
          .split [
            .leaf 3003 1422,
            .leaf 3276 1317,
            .split [.leaf 13104 9129, .leaf 4368 2577],
            .leaf 14040 7113,
            .leaf 156 105,
            .leaf 26 13,
            .leaf 936 129,
            .leaf 10920 1233,
            .leaf 1001 36,
            .leaf 273 204,
            .leaf 39 21,
            .leaf 12285 9003,
            .leaf 468 201
          ],
          .leaf 44 17,
          .leaf 1848 1065,
          .leaf 99 12,
          .leaf 308 169
        ]
      ]
    ],
    .split [.leaf 216 57, .leaf 1080 813],
    .leaf 135 48
  ]

def compactOTree_0_1_1_1_3 : CoverTree :=
  .leaf 20 9

def compactOTree_0_1_1_1_4 : CoverTree :=
  .leaf 5 0

def compactOTree_0_1_1_1 : CoverTree :=
  .split [compactOTree_0_1_1_1_0, compactOTree_0_1_1_1_1, compactOTree_0_1_1_1_2, compactOTree_0_1_1_1_3, compactOTree_0_1_1_1_4]

def compactOTree_0_1_1_2 : CoverTree :=
  .leaf 36 33

def compactOTree_0_1_1 : CoverTree :=
  .split [compactOTree_0_1_1_0, compactOTree_0_1_1_1, compactOTree_0_1_1_2]

def compactOTree_0_1 : CoverTree :=
  .split [compactOTree_0_1_0, compactOTree_0_1_1]

def compactOTree_0 : CoverTree :=
  .split [compactOTree_0_0, compactOTree_0_1]

def compactOTree_1 : CoverTree :=
  .leaf 3 1

def compactOTree_2_0 : CoverTree :=
  .leaf 6 2

def compactOTree_2_1_0 : CoverTree :=
  .leaf 5 0

def compactOTree_2_1_1 : CoverTree :=
  .leaf 30 11

def compactOTree_2_1_2_0_0 : CoverTree :=
  .leaf 50 17

def compactOTree_2_1_2_0_1_0 : CoverTree :=
  .split [
    .leaf 140 77,
    .leaf 6300 977,
    .split [
      .split [
        .split [.leaf 2400 1877, .leaf 16800 10277],
        .split [
          .leaf 800 77,
          .split [.leaf 2240 1597, .leaf 6720 2717]
        ]
      ],
      .split [
        .split [
          .leaf 26 13,
          .leaf 7644 4649,
          .leaf 975 302,
          .leaf 260 37,
          .leaf 5733 5531,
          .leaf 7800 4577,
          .leaf 27300 18677,
          .leaf 650 277,
          .leaf 1274 337,
          .leaf 455 267,
          .split [.leaf 7280 2017, .leaf 1040 457],
          .leaf 5096 5041,
          .leaf 1560 1097
        ],
        .leaf 17640 3137,
        .leaf 245 57,
        .split [
          .split [
            .leaf 1568 505,
            .split [.leaf 320 297, .leaf 4800 3977]
          ],
          .leaf 3920 897
        ],
        .leaf 3528 2129,
        .leaf 3675 1352,
        .leaf 98 85
      ]
    ],
    .leaf 35 12,
    .leaf 14 9,
    .leaf 3150 1427,
    .leaf 210 17
  ]

def compactOTree_2_1_2_0_1_1_0_0 : CoverTree :=
  .split [
    .split [
      .leaf 26 13,
      .leaf 5850 2177,
      .split [
        .split [
          .leaf 2496 857,
          .split [
            .leaf 8840 7617,
            .leaf 14144 7929,
            .leaf 2210 727,
            .leaf 6120 4337,
            .leaf 16575 13727,
            .leaf 3060 2717,
            .leaf 2550 377,
            .leaf 68 9,
            .leaf 1530 287,
            .leaf 306 89,
            .leaf 2720 537,
            .leaf 221 220,
            .leaf 204 5,
            .leaf 680 657,
            .leaf 510 17,
            .leaf 1275 227,
            .leaf 8568 3905
          ]
        ],
        .split [.leaf 4800 3977, .leaf 320 297]
      ],
      .leaf 1560 1097,
      .leaf 260 37,
      .leaf 650 277,
      .leaf 624 569,
      .leaf 975 302,
      .leaf 40950 38177,
      .leaf 1040 457,
      .leaf 2925 827,
      .leaf 7800 4577,
      .leaf 46800 21977
    ],
    .split [
      .split [
        .split [.leaf 4800 3977, .leaf 320 297],
        .split [
          .split [
            .leaf 1274 337,
            .leaf 98 85,
            .leaf 3675 1352,
            .split [
              .leaf 2720 537,
              .leaf 8840 7617,
              .leaf 68 9,
              .leaf 510 17,
              .leaf 16575 13727,
              .leaf 221 220,
              .leaf 14144 7929,
              .leaf 1530 287,
              .leaf 1275 227,
              .leaf 3060 2717,
              .leaf 204 5,
              .leaf 2210 727,
              .leaf 306 89,
              .leaf 15470 12167,
              .leaf 2550 377,
              .leaf 680 657,
              .leaf 6120 4337
            ],
            .leaf 1568 505,
            .leaf 245 57,
            .split [
              .leaf 680 657,
              .leaf 6120 4337,
              .leaf 2720 537,
              .leaf 8840 7617,
              .leaf 68 9,
              .leaf 510 17,
              .leaf 16575 13727,
              .leaf 221 220,
              .leaf 14144 7929,
              .leaf 1530 287,
              .leaf 1275 227,
              .leaf 3060 2717,
              .leaf 204 5,
              .leaf 2210 727,
              .leaf 306 89,
              .leaf 15470 12167,
              .leaf 2550 377
            ]
          ],
          .leaf 2496 857
        ]
      ],
      .leaf 1560 1097,
      .leaf 260 37,
      .leaf 650 277,
      .leaf 624 569,
      .leaf 975 302,
      .leaf 27300 18677,
      .leaf 1040 457,
      .leaf 2925 827,
      .leaf 7800 4577,
      .leaf 455 267,
      .leaf 26 13,
      .leaf 5850 2177
    ],
    .leaf 210 17,
    .leaf 35 12,
    .leaf 140 77,
    .leaf 14 9,
    .split [
      .leaf 46800 21977,
      .leaf 26 13,
      .leaf 5850 2177,
      .split [
        .leaf 3060 2717,
        .leaf 476 109,
        .leaf 510 17,
        .split [
          .leaf 2720 537,
          .split [.leaf 320 297, .leaf 4800 3977]
        ],
        .leaf 2550 377,
        .leaf 2210 727,
        .leaf 1275 227,
        .leaf 221 220,
        .leaf 68 9,
        .leaf 6120 4337,
        .leaf 1190 1117,
        .leaf 204 5,
        .leaf 1530 287,
        .leaf 714 263,
        .leaf 1428 137,
        .leaf 680 657,
        .leaf 306 89
      ],
      .leaf 1560 1097,
      .leaf 260 37,
      .leaf 650 277,
      .leaf 624 569,
      .leaf 975 302,
      .split [
        .leaf 4760 1257,
        .leaf 68 9,
        .leaf 6120 4337,
        .leaf 1190 1117,
        .leaf 204 5,
        .leaf 1530 287,
        .leaf 714 263,
        .leaf 1428 137,
        .leaf 680 657,
        .leaf 306 89,
        .leaf 3060 2717,
        .leaf 476 109,
        .leaf 510 17,
        .split [
          .leaf 2720 537,
          .split [.leaf 320 297, .leaf 4800 3977]
        ],
        .leaf 2550 377,
        .leaf 7140 557,
        .leaf 1275 227
      ],
      .leaf 1040 457,
      .leaf 2925 827,
      .leaf 7800 4577
    ]
  ]

def compactOTree_2_1_2_0_1_1_0_1 : CoverTree :=
  .split [
    .split [.leaf 4320 2177, .leaf 21600 12977],
    .split [
      .split [
        .leaf 14 9,
        .leaf 14175 9827,
        .leaf 210 17,
        .leaf 140 77,
        .split [
          .leaf 1275 227,
          .leaf 68 9,
          .leaf 1190 1117,
          .leaf 1530 287,
          .leaf 1428 137,
          .leaf 306 89,
          .leaf 476 109,
          .leaf 12240 9377,
          .leaf 7140 557,
          .leaf 4760 1257,
          .leaf 6120 4337,
          .leaf 204 5,
          .leaf 714 263,
          .leaf 680 657,
          .leaf 3060 2717,
          .leaf 510 17,
          .leaf 2550 377
        ],
        .split [
          .split [
            .split [
              .leaf 306 89,
              .leaf 204 5,
              .leaf 1275 227,
              .leaf 4080 2897,
              .leaf 16575 13727,
              .leaf 68 9,
              .leaf 12240 9377,
              .leaf 680 657,
              .leaf 15470 12167,
              .leaf 2210 727,
              .leaf 3060 2717,
              .leaf 1530 287,
              .leaf 221 220,
              .leaf 510 17,
              .leaf 8840 7617,
              .leaf 6120 4337,
              .leaf 2550 377
            ],
            .split [
              .leaf 68 9,
              .leaf 12240 9377,
              .leaf 680 657,
              .leaf 15470 12167,
              .leaf 2210 727,
              .leaf 3060 2717,
              .leaf 1530 287,
              .leaf 221 220,
              .leaf 510 17,
              .leaf 8840 7617,
              .leaf 6120 4337,
              .leaf 2550 377,
              .leaf 306 89,
              .leaf 204 5,
              .leaf 1275 227,
              .leaf 4080 2897,
              .leaf 16575 13727
            ],
            .leaf 1274 337,
            .leaf 3920 897,
            .leaf 98 85,
            .leaf 245 57,
            .leaf 3675 1352
          ],
          .leaf 7800 4577,
          .leaf 975 302,
          .leaf 1560 1097,
          .leaf 455 267,
          .leaf 27300 18677,
          .leaf 260 37,
          .leaf 26 13,
          .leaf 7280 2017,
          .leaf 650 277,
          .leaf 5850 2177,
          .leaf 2925 827,
          .leaf 8775 2402
        ],
        .leaf 35 12
      ],
      .leaf 16200 377,
      .leaf 4050 3077
    ],
    .leaf 10800 9377
  ]

def compactOTree_2_1_2_0_1_1_0 : CoverTree :=
  .split [compactOTree_2_1_2_0_1_1_0_0, compactOTree_2_1_2_0_1_1_0_1]

def compactOTree_2_1_2_0_1_1_1 : CoverTree :=
  .split [
    .split [.leaf 7200 1277, .leaf 800 77],
    .split [
      .split [
        .split [
          .leaf 50400 3077,
          .leaf 35 12,
          .split [.leaf 75600 31877, .leaf 302400 132677, .leaf 1728 197],
          .leaf 140 77,
          .leaf 16800 10277,
          .leaf 14 9,
          .leaf 210 17
        ],
        .leaf 576 485
      ],
      .leaf 2400 1877
    ]
  ]

def compactOTree_2_1_2_0_1_1 : CoverTree :=
  .split [compactOTree_2_1_2_0_1_1_0, compactOTree_2_1_2_0_1_1_1]

def compactOTree_2_1_2_0_1_2 : CoverTree :=
  .leaf 900 677

def compactOTree_2_1_2_0_1 : CoverTree :=
  .split [compactOTree_2_1_2_0_1_0, compactOTree_2_1_2_0_1_1, compactOTree_2_1_2_0_1_2]

def compactOTree_2_1_2_0_2 : CoverTree :=
  .leaf 300 137

def compactOTree_2_1_2_0_3 : CoverTree :=
  .split [
    .leaf 350 197,
    .leaf 140 77,
    .leaf 525 272,
    .leaf 35 12,
    .leaf 2100 1397,
    .leaf 210 17,
    .leaf 14 9
  ]

def compactOTree_2_1_2_0_4 : CoverTree :=
  .leaf 75 32

def compactOTree_2_1_2_0 : CoverTree :=
  .split [compactOTree_2_1_2_0_0, compactOTree_2_1_2_0_1, compactOTree_2_1_2_0_2, compactOTree_2_1_2_0_3, compactOTree_2_1_2_0_4]

def compactOTree_2_1_2_1 : CoverTree :=
  .split [
    .split [
      .split [
        .leaf 35 12,
        .leaf 210 17,
        .leaf 350 197,
        .leaf 525 272,
        .leaf 1400 1047,
        .leaf 14 9,
        .leaf 56 7
      ],
      .leaf 50 17,
      .leaf 200 87,
      .leaf 75 32,
      .leaf 600 527
    ],
    .leaf 8 3
  ]

def compactOTree_2_1_2 : CoverTree :=
  .split [compactOTree_2_1_2_0, compactOTree_2_1_2_1]

def compactOTree_2_1_3 : CoverTree :=
  .leaf 15 8

def compactOTree_2_1_4 : CoverTree :=
  .split [
    .leaf 20 9,
    .split [.leaf 8 3, .leaf 120 119]
  ]

def compactOTree_2_1 : CoverTree :=
  .split [compactOTree_2_1_0, compactOTree_2_1_1, compactOTree_2_1_2, compactOTree_2_1_3, compactOTree_2_1_4]

def compactOTree_2 : CoverTree :=
  .split [compactOTree_2_0, compactOTree_2_1]

def compactOTree : CoverTree :=
  .split [compactOTree_0, compactOTree_1, compactOTree_2]

theorem compactOTree_0_0_0_ok : compactOTree_0_0_0.checkWithMap compactOCongMap 18 0 = true := by
  decide

theorem compactOTree_0_0_1_ok : compactOTree_0_0_1.checkWithMap compactOCongMap 18 6 = true := by
  decide

theorem compactOTree_0_0_2_0_ok : compactOTree_0_0_2_0.checkWithMap compactOCongMap 54 12 = true := by
  decide

theorem compactOTree_0_0_2_1_ok : compactOTree_0_0_2_1.checkWithMap compactOCongMap 54 30 = true := by
  decide

theorem compactOTree_0_0_2_2_ok : compactOTree_0_0_2_2.checkWithMap compactOCongMap 54 48 = true := by
  decide

theorem compactOTree_0_0_2_ok : compactOTree_0_0_2.checkWithMap compactOCongMap 18 12 = true := by
  change (compactOTree_0_0_2_0.checkWithMap compactOCongMap 54 12 && (compactOTree_0_0_2_1.checkWithMap compactOCongMap 54 30 && (compactOTree_0_0_2_2.checkWithMap compactOCongMap 54 48 && true))) = true
  simp only [compactOTree_0_0_2_0_ok, compactOTree_0_0_2_1_ok, compactOTree_0_0_2_2_ok, Bool.and_self]

theorem compactOTree_0_0_ok : compactOTree_0_0.checkWithMap compactOCongMap 6 0 = true := by
  change (compactOTree_0_0_0.checkWithMap compactOCongMap 18 0 && (compactOTree_0_0_1.checkWithMap compactOCongMap 18 6 && (compactOTree_0_0_2.checkWithMap compactOCongMap 18 12 && true))) = true
  simp only [compactOTree_0_0_0_ok, compactOTree_0_0_1_ok, compactOTree_0_0_2_ok, Bool.and_self]

theorem compactOTree_0_1_0_ok : compactOTree_0_1_0.checkWithMap compactOCongMap 12 3 = true := by
  decide

theorem compactOTree_0_1_1_0_ok : compactOTree_0_1_1_0.checkWithMap compactOCongMap 36 9 = true := by
  decide

theorem compactOTree_0_1_1_1_0_0_ok : compactOTree_0_1_1_1_0_0.checkWithMap compactOCongMap 1260 21 = true := by
  decide

theorem compactOTree_0_1_1_1_0_1_ok : compactOTree_0_1_1_1_0_1.checkWithMap compactOCongMap 1260 201 = true := by
  decide

theorem compactOTree_0_1_1_1_0_2_ok : compactOTree_0_1_1_1_0_2.checkWithMap compactOCongMap 1260 381 = true := by
  decide

theorem compactOTree_0_1_1_1_0_3_ok : compactOTree_0_1_1_1_0_3.checkWithMap compactOCongMap 1260 561 = true := by
  decide

theorem compactOTree_0_1_1_1_0_4_ok : compactOTree_0_1_1_1_0_4.checkWithMap compactOCongMap 1260 741 = true := by
  decide

theorem compactOTree_0_1_1_1_0_5_ok : compactOTree_0_1_1_1_0_5.checkWithMap compactOCongMap 1260 921 = true := by
  decide

theorem compactOTree_0_1_1_1_0_6_ok : compactOTree_0_1_1_1_0_6.checkWithMap compactOCongMap 1260 1101 = true := by
  decide

theorem compactOTree_0_1_1_1_0_ok : compactOTree_0_1_1_1_0.checkWithMap compactOCongMap 180 21 = true := by
  change (compactOTree_0_1_1_1_0_0.checkWithMap compactOCongMap 1260 21 && (compactOTree_0_1_1_1_0_1.checkWithMap compactOCongMap 1260 201 && (compactOTree_0_1_1_1_0_2.checkWithMap compactOCongMap 1260 381 && (compactOTree_0_1_1_1_0_3.checkWithMap compactOCongMap 1260 561 && (compactOTree_0_1_1_1_0_4.checkWithMap compactOCongMap 1260 741 && (compactOTree_0_1_1_1_0_5.checkWithMap compactOCongMap 1260 921 && (compactOTree_0_1_1_1_0_6.checkWithMap compactOCongMap 1260 1101 && true))))))) = true
  simp only [compactOTree_0_1_1_1_0_0_ok, compactOTree_0_1_1_1_0_1_ok, compactOTree_0_1_1_1_0_2_ok, compactOTree_0_1_1_1_0_3_ok, compactOTree_0_1_1_1_0_4_ok, compactOTree_0_1_1_1_0_5_ok, compactOTree_0_1_1_1_0_6_ok, Bool.and_self]

theorem compactOTree_0_1_1_1_1_ok : compactOTree_0_1_1_1_1.checkWithMap compactOCongMap 180 57 = true := by
  decide

theorem compactOTree_0_1_1_1_2_ok : compactOTree_0_1_1_1_2.checkWithMap compactOCongMap 180 93 = true := by
  decide

theorem compactOTree_0_1_1_1_3_ok : compactOTree_0_1_1_1_3.checkWithMap compactOCongMap 180 129 = true := by
  decide

theorem compactOTree_0_1_1_1_4_ok : compactOTree_0_1_1_1_4.checkWithMap compactOCongMap 180 165 = true := by
  decide

theorem compactOTree_0_1_1_1_ok : compactOTree_0_1_1_1.checkWithMap compactOCongMap 36 21 = true := by
  change (compactOTree_0_1_1_1_0.checkWithMap compactOCongMap 180 21 && (compactOTree_0_1_1_1_1.checkWithMap compactOCongMap 180 57 && (compactOTree_0_1_1_1_2.checkWithMap compactOCongMap 180 93 && (compactOTree_0_1_1_1_3.checkWithMap compactOCongMap 180 129 && (compactOTree_0_1_1_1_4.checkWithMap compactOCongMap 180 165 && true))))) = true
  simp only [compactOTree_0_1_1_1_0_ok, compactOTree_0_1_1_1_1_ok, compactOTree_0_1_1_1_2_ok, compactOTree_0_1_1_1_3_ok, compactOTree_0_1_1_1_4_ok, Bool.and_self]

theorem compactOTree_0_1_1_2_ok : compactOTree_0_1_1_2.checkWithMap compactOCongMap 36 33 = true := by
  decide

theorem compactOTree_0_1_1_ok : compactOTree_0_1_1.checkWithMap compactOCongMap 12 9 = true := by
  change (compactOTree_0_1_1_0.checkWithMap compactOCongMap 36 9 && (compactOTree_0_1_1_1.checkWithMap compactOCongMap 36 21 && (compactOTree_0_1_1_2.checkWithMap compactOCongMap 36 33 && true))) = true
  simp only [compactOTree_0_1_1_0_ok, compactOTree_0_1_1_1_ok, compactOTree_0_1_1_2_ok, Bool.and_self]

theorem compactOTree_0_1_ok : compactOTree_0_1.checkWithMap compactOCongMap 6 3 = true := by
  change (compactOTree_0_1_0.checkWithMap compactOCongMap 12 3 && (compactOTree_0_1_1.checkWithMap compactOCongMap 12 9 && true)) = true
  simp only [compactOTree_0_1_0_ok, compactOTree_0_1_1_ok, Bool.and_self]

theorem compactOTree_0_ok : compactOTree_0.checkWithMap compactOCongMap 3 0 = true := by
  change (compactOTree_0_0.checkWithMap compactOCongMap 6 0 && (compactOTree_0_1.checkWithMap compactOCongMap 6 3 && true)) = true
  simp only [compactOTree_0_0_ok, compactOTree_0_1_ok, Bool.and_self]

theorem compactOTree_1_ok : compactOTree_1.checkWithMap compactOCongMap 3 1 = true := by
  decide

theorem compactOTree_2_0_ok : compactOTree_2_0.checkWithMap compactOCongMap 6 2 = true := by
  decide

theorem compactOTree_2_1_0_ok : compactOTree_2_1_0.checkWithMap compactOCongMap 30 5 = true := by
  decide

theorem compactOTree_2_1_1_ok : compactOTree_2_1_1.checkWithMap compactOCongMap 30 11 = true := by
  decide

theorem compactOTree_2_1_2_0_0_ok : compactOTree_2_1_2_0_0.checkWithMap compactOCongMap 300 17 = true := by
  decide

theorem compactOTree_2_1_2_0_1_0_ok : compactOTree_2_1_2_0_1_0.checkWithMap compactOCongMap 900 77 = true := by
  decide

theorem compactOTree_2_1_2_0_1_1_0_0_ok : compactOTree_2_1_2_0_1_1_0_0.checkWithMap compactOCongMap 3600 377 = true := by
  decide

theorem compactOTree_2_1_2_0_1_1_0_1_ok : compactOTree_2_1_2_0_1_1_0_1.checkWithMap compactOCongMap 3600 2177 = true := by
  decide

theorem compactOTree_2_1_2_0_1_1_0_ok : compactOTree_2_1_2_0_1_1_0.checkWithMap compactOCongMap 1800 377 = true := by
  change (compactOTree_2_1_2_0_1_1_0_0.checkWithMap compactOCongMap 3600 377 && (compactOTree_2_1_2_0_1_1_0_1.checkWithMap compactOCongMap 3600 2177 && true)) = true
  simp only [compactOTree_2_1_2_0_1_1_0_0_ok, compactOTree_2_1_2_0_1_1_0_1_ok, Bool.and_self]

theorem compactOTree_2_1_2_0_1_1_1_ok : compactOTree_2_1_2_0_1_1_1.checkWithMap compactOCongMap 1800 1277 = true := by
  decide

theorem compactOTree_2_1_2_0_1_1_ok : compactOTree_2_1_2_0_1_1.checkWithMap compactOCongMap 900 377 = true := by
  change (compactOTree_2_1_2_0_1_1_0.checkWithMap compactOCongMap 1800 377 && (compactOTree_2_1_2_0_1_1_1.checkWithMap compactOCongMap 1800 1277 && true)) = true
  simp only [compactOTree_2_1_2_0_1_1_0_ok, compactOTree_2_1_2_0_1_1_1_ok, Bool.and_self]

theorem compactOTree_2_1_2_0_1_2_ok : compactOTree_2_1_2_0_1_2.checkWithMap compactOCongMap 900 677 = true := by
  decide

theorem compactOTree_2_1_2_0_1_ok : compactOTree_2_1_2_0_1.checkWithMap compactOCongMap 300 77 = true := by
  change (compactOTree_2_1_2_0_1_0.checkWithMap compactOCongMap 900 77 && (compactOTree_2_1_2_0_1_1.checkWithMap compactOCongMap 900 377 && (compactOTree_2_1_2_0_1_2.checkWithMap compactOCongMap 900 677 && true))) = true
  simp only [compactOTree_2_1_2_0_1_0_ok, compactOTree_2_1_2_0_1_1_ok, compactOTree_2_1_2_0_1_2_ok, Bool.and_self]

theorem compactOTree_2_1_2_0_2_ok : compactOTree_2_1_2_0_2.checkWithMap compactOCongMap 300 137 = true := by
  decide

theorem compactOTree_2_1_2_0_3_ok : compactOTree_2_1_2_0_3.checkWithMap compactOCongMap 300 197 = true := by
  decide

theorem compactOTree_2_1_2_0_4_ok : compactOTree_2_1_2_0_4.checkWithMap compactOCongMap 300 257 = true := by
  decide

theorem compactOTree_2_1_2_0_ok : compactOTree_2_1_2_0.checkWithMap compactOCongMap 60 17 = true := by
  change (compactOTree_2_1_2_0_0.checkWithMap compactOCongMap 300 17 && (compactOTree_2_1_2_0_1.checkWithMap compactOCongMap 300 77 && (compactOTree_2_1_2_0_2.checkWithMap compactOCongMap 300 137 && (compactOTree_2_1_2_0_3.checkWithMap compactOCongMap 300 197 && (compactOTree_2_1_2_0_4.checkWithMap compactOCongMap 300 257 && true))))) = true
  simp only [compactOTree_2_1_2_0_0_ok, compactOTree_2_1_2_0_1_ok, compactOTree_2_1_2_0_2_ok, compactOTree_2_1_2_0_3_ok, compactOTree_2_1_2_0_4_ok, Bool.and_self]

theorem compactOTree_2_1_2_1_ok : compactOTree_2_1_2_1.checkWithMap compactOCongMap 60 47 = true := by
  decide

theorem compactOTree_2_1_2_ok : compactOTree_2_1_2.checkWithMap compactOCongMap 30 17 = true := by
  change (compactOTree_2_1_2_0.checkWithMap compactOCongMap 60 17 && (compactOTree_2_1_2_1.checkWithMap compactOCongMap 60 47 && true)) = true
  simp only [compactOTree_2_1_2_0_ok, compactOTree_2_1_2_1_ok, Bool.and_self]

theorem compactOTree_2_1_3_ok : compactOTree_2_1_3.checkWithMap compactOCongMap 30 23 = true := by
  decide

theorem compactOTree_2_1_4_ok : compactOTree_2_1_4.checkWithMap compactOCongMap 30 29 = true := by
  decide

theorem compactOTree_2_1_ok : compactOTree_2_1.checkWithMap compactOCongMap 6 5 = true := by
  change (compactOTree_2_1_0.checkWithMap compactOCongMap 30 5 && (compactOTree_2_1_1.checkWithMap compactOCongMap 30 11 && (compactOTree_2_1_2.checkWithMap compactOCongMap 30 17 && (compactOTree_2_1_3.checkWithMap compactOCongMap 30 23 && (compactOTree_2_1_4.checkWithMap compactOCongMap 30 29 && true))))) = true
  simp only [compactOTree_2_1_0_ok, compactOTree_2_1_1_ok, compactOTree_2_1_2_ok, compactOTree_2_1_3_ok, compactOTree_2_1_4_ok, Bool.and_self]

theorem compactOTree_2_ok : compactOTree_2.checkWithMap compactOCongMap 3 2 = true := by
  change (compactOTree_2_0.checkWithMap compactOCongMap 6 2 && (compactOTree_2_1.checkWithMap compactOCongMap 6 5 && true)) = true
  simp only [compactOTree_2_0_ok, compactOTree_2_1_ok, Bool.and_self]

theorem compactOTree_ok : compactOTree.checkWithMap compactOCongMap 1 0 = true := by
  change (compactOTree_0.checkWithMap compactOCongMap 3 0 && (compactOTree_1.checkWithMap compactOCongMap 3 1 && (compactOTree_2.checkWithMap compactOCongMap 3 2 && true))) = true
  simp only [compactOTree_0_ok, compactOTree_1_ok, compactOTree_2_ok, Bool.and_self]

theorem compactO_mem_prime (p : ℕ × ℤ) (hp : p ∈ compactOCongMap.toIntList) :
    3 ≤ p.1 ∧ 2 * p.1 + 1 ≤ 604801 ∧ Nat.Prime (2 * p.1 + 1) := by
  simp only [CongMap.toIntList, List.mem_map] at hp
  obtain ⟨⟨q, r⟩, hmem, rfl⟩ := hp
  have hps := buildPrimeBST_sound compactOBasePrimes compactOPrimeBST compactO_base_ok
  exact CompactWitnessTree.checkPrimes_sound compactOPrimeBST hps
    compactOWitnessTree compactO_primes_ok (q, r) hmem

/-- Concrete 252-congruence `StrictCoveringSystem ℤ` for Compact System O (`3 ≤ q`,
`2q + 1 ≤ 604801` prime). -/
def systemOCompactCovering : StrictCoveringSystem ℤ :=
  strictCoveringSystemOfList
    compactOCongMap.toIntList
    (fun p hp => by have := (compactO_mem_prime p hp).1; omega)
    (CongMap.nodup_intList_of_checkBST compactOCongMap compactO_bst_ok)
    (CoverTree.covers_all_withMap compactOCongMap compactOTree compactOTree_ok)

theorem systemOCompactCovering_card :
    @Fintype.card systemOCompactCovering.ι systemOCompactCovering.fintypeIndex = 252 := by
  change Fintype.card (Fin compactOCongMap.toIntList.length) = 252
  rw [Fintype.card_fin]
  simp only [CongMap.toIntList, List.length_map, compactOCongMap,
    CompactWitnessTree.toCongMap_length, compactO_size_ok]

/-- **Compact System O World Record (252 congruences, `max p = 604,801`)**:
There exists a 252-congruence `StrictCoveringSystem ℤ` whose moduli are all distinct integers
`q ≥ 3` with `2 * q + 1 ≤ 604801` and `Nat.Prime (2 * q + 1)`. -/
theorem exists_system_O_covering_252 :
    ∃ c : StrictCoveringSystem ℤ,
      @Fintype.card c.ι c.fintypeIndex = 252 ∧
      ∀ i, ∃ (q : ℕ), 3 ≤ q ∧ 2 * q + 1 ≤ 604801 ∧ Nat.Prime (2 * q + 1) ∧
        c.moduli i = Ideal.span {(q : ℤ)} := by
  refine ⟨systemOCompactCovering, systemOCompactCovering_card, fun i => ?_⟩
  have hmem := compactOCongMap.toIntList.get_mem i
  obtain ⟨hge3, hmax, hprime⟩ := compactO_mem_prime _ hmem
  refine ⟨(compactOCongMap.toIntList.get i).1, hge3, hmax, hprime, ?_⟩
  simp only [systemOCompactCovering, strictCoveringSystemOfList]

/-- Concrete 253-congruence `StrictCoveringSystem ℤ` combining `0 mod 2` (`p = 3`) on even
integers with Compact System O (`2 * q`, `2 * r + 1`) on odd integers, strictly avoiding `p = 5`
with all primes `≤ 604801`. -/
def erdos273AvoidingFiveCompactList : List (ℕ × ℤ) :=
  (2, 0) :: compactOCongMap.toIntList.map (fun p => (2 * p.1, 2 * p.2 + 1))

theorem erdos273AvoidingFiveCompactList_nodup :
    (erdos273AvoidingFiveCompactList.map Prod.fst).Nodup := by
  simp only [erdos273AvoidingFiveCompactList, List.map_cons, List.map_map, Function.comp_def,
    List.nodup_cons]
  constructor
  · intro hmem
    obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
    have hge3 := (compactO_mem_prime p hp).1
    omega
  · have hnodup := CongMap.nodup_intList_of_checkBST compactOCongMap compactO_bst_ok
    have hmul2 : Function.Injective (fun q : ℕ => 2 * q) := by
      intro a b hab
      dsimp at hab
      omega
    have heq :
        List.map (fun x : ℕ × ℤ => 2 * x.1) compactOCongMap.toIntList =
        (compactOCongMap.toIntList.map Prod.fst).map (fun q => 2 * q) := by
      simp [List.map_map, Function.comp_def]
    rw [heq]
    exact hnodup.map hmul2

theorem erdos273AvoidingFiveCompactList_prime (p : ℕ × ℤ)
    (hp : p ∈ erdos273AvoidingFiveCompactList) :
    Nat.Prime (p.1 + 1) ∧ 3 ≤ p.1 + 1 ∧ p.1 + 1 ≠ 5 ∧ p.1 + 1 ≤ 604801 := by
  simp only [erdos273AvoidingFiveCompactList, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | ⟨⟨q, r⟩, hmem, rfl⟩
  · exact ⟨Nat.prime_three, by omega, by omega, by omega⟩
  · obtain ⟨hge3, hmax, hprime⟩ := compactO_mem_prime (q, r) hmem
    exact ⟨hprime, by omega, by omega, by omega⟩

theorem erdos273AvoidingFiveCompactList_cover (x : ℤ) :
    ∃ p ∈ erdos273AvoidingFiveCompactList, (p.1 : ℤ) ∣ (x - p.2) := by
  rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨(2, 0), List.mem_cons_self, ⟨k, ?_⟩⟩
    push_cast
    linarith
  · obtain ⟨⟨q, r⟩, hmem, ⟨t, ht⟩⟩ :=
      CoverTree.covers_all_withMap compactOCongMap compactOTree compactOTree_ok k
    refine ⟨(2 * q, 2 * r + 1),
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(q, r), hmem, rfl⟩), ⟨t, ?_⟩⟩
    push_cast
    linarith

/-- Explicit 253-congruence `StrictCoveringSystem ℤ` with distinct moduli `p - 1` (`p ≥ 3` prime,
`p ≠ 5`, `p ≤ 604801`). -/
def erdos273AvoidingFiveCompactCovering : StrictCoveringSystem ℤ :=
  strictCoveringSystemOfList
    erdos273AvoidingFiveCompactList
    (fun p hp => by have := (erdos273AvoidingFiveCompactList_prime p hp).2.1; omega)
    erdos273AvoidingFiveCompactList_nodup
    erdos273AvoidingFiveCompactList_cover

theorem erdos273AvoidingFiveCompactCovering_card :
    @Fintype.card erdos273AvoidingFiveCompactCovering.ι
      erdos273AvoidingFiveCompactCovering.fintypeIndex = 253 := by
  change Fintype.card (Fin erdos273AvoidingFiveCompactList.length) = 253
  rw [Fintype.card_fin]
  simp only [erdos273AvoidingFiveCompactList, List.length_cons, List.length_map,
    CongMap.toIntList, compactOCongMap, CompactWitnessTree.toCongMap_length, compactO_size_ok]

/-- **Erdős #273 Avoiding `p = 5` World Record (253 congruences, `max p = 604,801`)**:
There exists a 253-congruence `StrictCoveringSystem ℤ` whose moduli are distinct integers
`p - 1` with `p ≥ 3` prime, `p ≠ 5`, and `p ≤ 604801`. -/
theorem exists_erdos273_avoiding_five_253 :
    ∃ c : StrictCoveringSystem ℤ,
      @Fintype.card c.ι c.fintypeIndex = 253 ∧
      ∀ i, ∃ (p : ℕ), p.Prime ∧ 3 ≤ p ∧ p ≠ 5 ∧ p ≤ 604801 ∧
        c.moduli i = Ideal.span {↑(p - 1)} := by
  refine ⟨erdos273AvoidingFiveCompactCovering, erdos273AvoidingFiveCompactCovering_card, fun i => ?_⟩
  have hmem := erdos273AvoidingFiveCompactList.get_mem i
  obtain ⟨hprime, hge3, hne5, hmax⟩ := erdos273AvoidingFiveCompactList_prime _ hmem
  refine ⟨(erdos273AvoidingFiveCompactList.get i).1 + 1, hprime, hge3, hne5, hmax, ?_⟩
  simp only [erdos273AvoidingFiveCompactCovering, strictCoveringSystemOfList, Nat.add_sub_cancel]

end Erdos273
