module

public import Erdos195.BandJoint

@[expose] public section
namespace Erdos195

/- A finite certificate on three radial cuts. Each comparison follows from
a cut, transitivity, or exclusion of an increasing four-term progression.
A trial assumes the reverse comparison and ends with a two-cycle. -/
namespace CutGrid

private structure Grid (p : ℤ → ℕ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  cut : ∀ x y, bandIndex x < bandIndex y → p x < p y

variable {p : ℤ → ℕ}

private theorem Grid.flip (g : Grid p) (x y : ℤ) (ne : x ≠ y)
    (h : p y < p x → False) : p x < p y :=
  lt_of_le_of_ne (le_of_not_gt h) (g.inj.ne ne)

private theorem Grid.ap (g : Grid p) (x y z w : ℤ) (eq : z = 2*y-x ∧ w = 3*y-2*x)
    (a : p x < p y) (b : p y < p z) (c : p z < p w) : False := by
  obtain ⟨rfl,rfl⟩ := eq
  exact g.free x y a b c

private theorem Grid.first (g : Grid p) (x y z w : ℤ)
    (h : x ≠ y ∧ z = 2*y-x ∧ w = 3*y-2*x)
    (b : p y < p z) (c : p z < p w) : p y < p x :=
  g.flip _ _ h.1.symm (fun a => g.ap x y z w h.2 a b c)

private theorem Grid.middle (g : Grid p) (x y z w : ℤ)
    (h : y ≠ z ∧ z = 2*y-x ∧ w = 3*y-2*x)
    (a : p x < p y) (c : p z < p w) : p z < p y :=
  g.flip _ _ h.1.symm (fun b => g.ap x y z w h.2 a b c)

private theorem Grid.last (g : Grid p) (x y z w : ℤ)
    (h : z ≠ w ∧ z = 2*y-x ∧ w = 3*y-2*x)
    (a : p x < p y) (b : p y < p z) : p w < p z :=
  g.flip _ _ h.1.symm (fun c => g.ap x y z w h.2 a b c)

private theorem edge0 (g : Grid p) : p (-38) < p (-25) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-25) < p (-12) := g.middle 1 (-12) (-25) (-38) (by decide) (g.cut 1 (-12) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-12) (-25) (by decide))

private theorem edge1 (g : Grid p) : p (-53) < p (-30) :=
  g.middle (-7) (-30) (-53) (-76) (by decide) (g.cut (-7) (-30) (by decide)) (g.cut (-53) (-76) (by decide))

private theorem edge2 (g : Grid p) : p (-32) < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p (-12) := g.middle (-2) (-12) (-22) (-32) (by decide) (g.cut (-2) (-12) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-12) (-22) (by decide))

private theorem edge3 (g : Grid p) : p (-22) < p (-14) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-14) < p (-6) := g.middle 2 (-6) (-14) (-22) (by decide) (g.cut 2 (-6) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-6) (-14) (by decide))

private theorem edge4 (g : Grid p) : p (-32) < p (-14) :=
  lt_trans (edge2 g) (edge3 g)

private theorem edge5 (g : Grid p) : p (-50) < p (-24) :=
  g.middle 2 (-24) (-50) (-76) (by decide) (g.cut 2 (-24) (by decide)) (g.cut (-50) (-76) (by decide))

private theorem edge6 (g : Grid p) : p (-50) < p (-29) :=
  g.middle (-8) (-29) (-50) (-71) (by decide) (g.cut (-8) (-29) (by decide)) (g.cut (-50) (-71) (by decide))

private theorem edge7 (g : Grid p) : p (-24) < p (-16) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-16) < p (-8) := g.middle 0 (-8) (-16) (-24) (by decide) (g.cut 0 (-8) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-8) (-16) (by decide))

private theorem edge8 (g : Grid p) : p (-51) < p (-32) :=
  g.middle (-13) (-32) (-51) (-70) (by decide) (g.cut (-13) (-32) (by decide)) (g.cut (-51) (-70) (by decide))

private theorem edge9 (g : Grid p) : p (-46) < p (-22) :=
  g.middle 2 (-22) (-46) (-70) (by decide) (g.cut 2 (-22) (by decide)) (g.cut (-46) (-70) (by decide))

private theorem edge10 (g : Grid p) : p 20 < p 14 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 14 < p 8 := g.middle 2 8 14 20 (by decide) (g.cut 2 8 (by decide)) assumed
  exact lt_asymm h1 (g.cut 8 14 (by decide))

private theorem edge11 (g : Grid p) : p 23 < p 16 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 16 < p 9 := g.middle 2 9 16 23 (by decide) (g.cut 2 9 (by decide)) assumed
  exact lt_asymm h1 (g.cut 9 16 (by decide))

private theorem edge12 (g : Grid p) : p 26 < p 18 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 18 < p 10 := g.middle 2 10 18 26 (by decide) (g.cut 2 10 (by decide)) assumed
  exact lt_asymm h1 (g.cut 10 18 (by decide))

private theorem edge13 (g : Grid p) : p 10 < p 6 :=
  g.middle 2 6 10 14 (by decide) (g.cut 2 6 (by decide)) (g.cut 10 14 (by decide))

private theorem edge14 (g : Grid p) : p 67 < p 31 :=
  g.middle (-5) 31 67 103 (by decide) (g.cut (-5) 31 (by decide)) (g.cut 67 103 (by decide))

private theorem edge15 (g : Grid p) : p (-25) < p 21 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 21 < p 67 := g.first 67 21 (-25) (-71) (by decide) assumed (g.cut (-25) (-71) (by decide))
  have h2 : p 21 < p 31 := lt_trans h1 (edge14 g)
  have h3 : p 21 < p 11 := g.middle 1 11 21 31 (by decide) (g.cut 1 11 (by decide)) h2
  exact lt_asymm h3 (g.cut 11 21 (by decide))

private theorem edge16 (g : Grid p) : p (-38) < p 21 :=
  lt_trans (edge0 g) (edge15 g)

private theorem edge17 (g : Grid p) : p (-66) < p (-32) :=
  g.middle 2 (-32) (-66) (-100) (by decide) (g.cut 2 (-32) (by decide)) (g.cut (-66) (-100) (by decide))

private theorem edge18 (g : Grid p) : p (-22) < p (-15) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-15) < p (-8) := g.middle (-1) (-8) (-15) (-22) (by decide) (g.cut (-1) (-8) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-8) (-15) (by decide))

private theorem edge19 (g : Grid p) : p (-32) < p (-15) :=
  lt_trans (edge2 g) (edge18 g)

private theorem edge20 (g : Grid p) : p (-66) < p (-15) :=
  lt_trans (edge17 g) (edge19 g)

private theorem edge21 (g : Grid p) : p 36 < p (-15) :=
  g.middle (-66) (-15) 36 87 (by decide) (edge20 g) (g.cut 36 87 (by decide))

private theorem edge22 (g : Grid p) : p (-69) < p (-34) :=
  g.middle 1 (-34) (-69) (-104) (by decide) (g.cut 1 (-34) (by decide)) (g.cut (-69) (-104) (by decide))

private theorem edge23 (g : Grid p) : p 25 < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p (-69) := g.first (-69) (-22) 25 72 (by decide) assumed (g.cut 25 72 (by decide))
  have h2 : p (-22) < p (-34) := lt_trans h1 (edge22 g)
  have h3 : p (-22) < p (-10) := g.middle 2 (-10) (-22) (-34) (by decide) (g.cut 2 (-10) (by decide)) h2
  exact lt_asymm h3 (g.cut (-10) (-22) (by decide))

private theorem edge24 (g : Grid p) : p 25 < p (-15) :=
  lt_trans (edge23 g) (edge18 g)

private theorem edge25 (g : Grid p) : p (-59) < p (-23) :=
  g.middle 13 (-23) (-59) (-95) (by decide) (g.cut 13 (-23) (by decide)) (g.cut (-59) (-95) (by decide))

private theorem edge26 (g : Grid p) : p (-23) < p (-15) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-15) < p (-7) := g.middle 1 (-7) (-15) (-23) (by decide) (g.cut 1 (-7) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-7) (-15) (by decide))

private theorem edge27 (g : Grid p) : p (-59) < p (-15) :=
  lt_trans (edge25 g) (edge26 g)

private theorem edge28 (g : Grid p) : p 29 < p (-15) :=
  g.middle (-59) (-15) 29 73 (by decide) (edge27 g) (g.cut 29 73 (by decide))

private theorem edge29 (g : Grid p) : p 36 < p 24 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 24 < p 12 := g.middle 0 12 24 36 (by decide) (g.cut 0 12 (by decide)) assumed
  exact lt_asymm h1 (g.cut 12 24 (by decide))

private theorem edge30 (g : Grid p) : p 65 < p 29 :=
  g.middle (-7) 29 65 101 (by decide) (g.cut (-7) 29 (by decide)) (g.cut 65 101 (by decide))

private theorem edge31 (g : Grid p) : p (-25) < p 20 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 20 < p 65 := g.first 65 20 (-25) (-70) (by decide) assumed (g.cut (-25) (-70) (by decide))
  have h2 : p 20 < p 29 := lt_trans h1 (edge30 g)
  have h3 : p 20 < p 11 := g.middle 2 11 20 29 (by decide) (g.cut 2 11 (by decide)) h2
  exact lt_asymm h3 (g.cut 11 20 (by decide))

private theorem edge32 (g : Grid p) : p (-38) < p 20 :=
  lt_trans (edge0 g) (edge31 g)

private theorem edge33 (g : Grid p) : p 21 < p 14 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 14 < p 7 := g.middle 0 7 14 21 (by decide) (g.cut 0 7 (by decide)) assumed
  exact lt_asymm h1 (g.cut 7 14 (by decide))

private theorem edge34 (g : Grid p) : p 32 < p 14 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 21 < p 32 := lt_trans (edge33 g) assumed
  have h2 : p 21 < p 10 := g.middle (-1) 10 21 32 (by decide) (g.cut (-1) 10 (by decide)) h1
  exact lt_asymm h2 (g.cut 10 21 (by decide))

private theorem edge35 (g : Grid p) : p 30 < p 20 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 20 < p 10 := g.middle 0 10 20 30 (by decide) (g.cut 0 10 (by decide)) assumed
  exact lt_asymm h1 (g.cut 10 20 (by decide))

private theorem edge36 (g : Grid p) : p 52 < p 29 :=
  g.middle 6 29 52 75 (by decide) (g.cut 6 29 (by decide)) (g.cut 52 75 (by decide))

private theorem edge37 (g : Grid p) : p (-11) < p (-6) :=
  g.middle (-1) (-6) (-11) (-16) (by decide) (g.cut (-1) (-6) (by decide)) (g.cut (-11) (-16) (by decide))

private theorem edge38 (g : Grid p) : p 68 < p 34 :=
  g.middle 0 34 68 102 (by decide) (g.cut 0 34 (by decide)) (g.cut 68 102 (by decide))

private theorem edge39 (g : Grid p) : p 68 < p 40 :=
  g.middle 12 40 68 96 (by decide) (g.cut 12 40 (by decide)) (g.cut 68 96 (by decide))

private theorem edge40 (g : Grid p) : p (-68) < p (-34) :=
  g.middle 0 (-34) (-68) (-102) (by decide) (g.cut 0 (-34) (by decide)) (g.cut (-68) (-102) (by decide))

private theorem edge41 (g : Grid p) : p 24 < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p (-68) := g.first (-68) (-22) 24 70 (by decide) assumed (g.cut 24 70 (by decide))
  have h2 : p (-22) < p (-34) := lt_trans h1 (edge40 g)
  have h3 : p (-22) < p (-10) := g.middle 2 (-10) (-22) (-34) (by decide) (g.cut 2 (-10) (by decide)) h2
  exact lt_asymm h3 (g.cut (-10) (-22) (by decide))

private theorem edge42 (g : Grid p) : p 24 < p (-15) :=
  lt_trans (edge41 g) (edge18 g)

private theorem edge43 (g : Grid p) : p 22 < p 15 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 15 < p 8 := g.middle 1 8 15 22 (by decide) (g.cut 1 8 (by decide)) assumed
  exact lt_asymm h1 (g.cut 8 15 (by decide))

private theorem edge44 (g : Grid p) : p 34 < p 23 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 23 < p 12 := g.middle 1 12 23 34 (by decide) (g.cut 1 12 (by decide)) assumed
  exact lt_asymm h1 (g.cut 12 23 (by decide))

private theorem edge45 (g : Grid p) : p 69 < p 32 :=
  g.middle (-5) 32 69 106 (by decide) (g.cut (-5) 32 (by decide)) (g.cut 69 106 (by decide))

private theorem edge46 (g : Grid p) : p (-25) < p 22 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 22 < p 69 := g.first 69 22 (-25) (-72) (by decide) assumed (g.cut (-25) (-72) (by decide))
  have h2 : p 22 < p 32 := lt_trans h1 (edge45 g)
  have h3 : p 22 < p 12 := g.middle 2 12 22 32 (by decide) (g.cut 2 12 (by decide)) h2
  exact lt_asymm h3 (g.cut 12 22 (by decide))

private theorem edge47 (g : Grid p) : p (-38) < p 22 :=
  lt_trans (edge0 g) (edge46 g)

private theorem edge48 (g : Grid p) : p 37 < p 25 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 25 < p 13 := g.middle 1 13 25 37 (by decide) (g.cut 1 13 (by decide)) assumed
  exact lt_asymm h1 (g.cut 13 25 (by decide))

private theorem edge49 (g : Grid p) : p 50 < p 28 :=
  g.middle 6 28 50 72 (by decide) (g.cut 6 28 (by decide)) (g.cut 50 72 (by decide))

private theorem edge50 (g : Grid p) : p 32 < p 22 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 22 < p 12 := g.middle 2 12 22 32 (by decide) (g.cut 2 12 (by decide)) assumed
  exact lt_asymm h1 (g.cut 12 22 (by decide))

private theorem edge51 (g : Grid p) : p (-58) < p (-23) :=
  g.middle 12 (-23) (-58) (-93) (by decide) (g.cut 12 (-23) (by decide)) (g.cut (-58) (-93) (by decide))

private theorem edge52 (g : Grid p) : p (-58) < p (-15) :=
  lt_trans (edge51 g) (edge26 g)

private theorem edge53 (g : Grid p) : p 28 < p (-15) :=
  g.middle (-58) (-15) 28 71 (by decide) (edge52 g) (g.cut 28 71 (by decide))

private theorem edge54 (g : Grid p) : p 35 < p 24 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 24 < p 13 := g.middle 2 13 24 35 (by decide) (g.cut 2 13 (by decide)) assumed
  exact lt_asymm h1 (g.cut 13 24 (by decide))

private theorem edge55 (g : Grid p) : p (-38) < p (-15) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p (-38) := lt_trans (edge18 g) assumed
  have h2 : p (-6) < p 10 := g.first 10 (-6) (-22) (-38) (by decide) (g.cut (-6) (-22) (by decide)) h1
  have h3 : p 42 < p 26 := g.last (-6) 10 26 42 (by decide) h2 (g.cut 10 26 (by decide))
  have h4 : p (-15) < p 21 := lt_trans assumed (edge16 g)
  have h5 : p 28 < p 21 := lt_trans (edge53 g) h4
  have h6 : p 28 < p 35 := g.first 35 28 21 14 (by decide) h5 (edge33 g)
  have h7 : p 28 < p 24 := lt_trans h6 (edge54 g)
  have h8 : p (-15) < p 20 := lt_trans assumed (edge32 g)
  have h9 : p 24 < p 20 := lt_trans (edge42 g) h8
  have h10 : p 28 < p 32 := g.first 32 28 24 20 (by decide) h7 h9
  have h11 : p 50 < p 32 := lt_trans (edge49 g) h10
  have h12 : p 50 < p 68 := g.first 68 50 32 14 (by decide) h11 (edge34 g)
  have h13 : p 50 < p 40 := lt_trans h12 (edge39 g)
  have h14 : p 30 < p 40 := g.middle 50 40 30 20 (by decide) h13 (edge35 g)
  have h15 : p (-6) < p 6 := lt_trans h2 (edge13 g)
  have h16 : p (-11) < p 6 := lt_trans (edge37 g) h15
  have h17 : p 40 < p 23 := g.last (-11) 6 23 40 (by decide) h16 (g.cut 6 23 (by decide))
  have h18 : p 30 < p 23 := lt_trans h14 h17
  have h19 : p 30 < p 37 := g.first 37 30 23 16 (by decide) h18 (edge11 g)
  have h20 : p 30 < p 25 := lt_trans h19 (edge48 g)
  have h21 : p 25 < p 20 := lt_trans (edge24 g) h8
  have h22 : p 15 < p 20 := g.last 30 25 20 15 (by decide) h20 h21
  have h23 : p 22 < p 20 := lt_trans (edge43 g) h22
  have h24 : p (-15) < p 22 := lt_trans assumed (edge47 g)
  have h25 : p 24 < p 22 := lt_trans (edge42 g) h24
  have h26 : p 18 < p 20 := g.last 24 22 20 18 (by decide) h25 h23
  have h27 : p 26 < p 20 := lt_trans (edge12 g) h26
  have h28 : p 26 < p 32 := g.first 32 26 20 14 (by decide) h27 (edge10 g)
  have h29 : p 42 < p 32 := lt_trans h3 h28
  have h30 : p 42 < p 52 := g.first 52 42 32 22 (by decide) h29 (edge50 g)
  have h31 : p 29 < p 22 := lt_trans (edge28 g) h24
  have h32 : p 29 < p 36 := g.first 36 29 22 15 (by decide) h31 (edge43 g)
  have h33 : p 52 < p 36 := lt_trans (edge36 g) h32
  have h34 : p 36 < p 20 := lt_trans (edge21 g) h8
  have h35 : p 52 < p 68 := g.first 68 52 36 20 (by decide) h33 h34
  have h36 : p 52 < p 34 := lt_trans h35 (edge38 g)
  have h37 : p 42 < p 34 := lt_trans h30 h36
  have h38 : p 29 < p 24 := lt_trans h32 (edge29 g)
  have h39 : p 24 < p 26 := g.first 26 24 22 20 (by decide) h25 h23
  have h40 : p 29 < p 26 := lt_trans h38 h39
  have h41 : p 16 < p 20 := g.last 28 24 20 16 (by decide) h7 h9
  have h42 : p 23 < p 20 := lt_trans (edge11 g) h41
  have h43 : p 23 < p 26 := g.middle 29 26 23 20 (by decide) h40 h42
  have h44 : p 34 < p 26 := lt_trans (edge44 g) h43
  have h45 : p 34 < p 42 := g.first 42 34 26 18 (by decide) h44 (edge12 g)
  exact lt_asymm h37 h45

private theorem edge56 (g : Grid p) : p 66 < p 39 :=
  g.middle 12 39 66 93 (by decide) (g.cut 12 39 (by decide)) (g.cut 66 93 (by decide))

private theorem edge57 (g : Grid p) : p 49 < p 26 :=
  g.middle 3 26 49 72 (by decide) (g.cut 3 26 (by decide)) (g.cut 49 72 (by decide))

private theorem edge58 (g : Grid p) : p 66 < p 29 :=
  g.middle (-8) 29 66 103 (by decide) (g.cut (-8) 29 (by decide)) (g.cut 66 103 (by decide))

private theorem edge59 (g : Grid p) : p (-26) < p 20 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 20 < p 66 := g.first 66 20 (-26) (-72) (by decide) assumed (g.cut (-26) (-72) (by decide))
  have h2 : p 20 < p 29 := lt_trans h1 (edge58 g)
  have h3 : p 20 < p 11 := g.middle 2 11 20 29 (by decide) (g.cut 2 11 (by decide)) h2
  exact lt_asymm h3 (g.cut 11 20 (by decide))

private theorem edge60 (g : Grid p) : p 22 < p 14 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 14 < p 6 := g.middle (-2) 6 14 22 (by decide) (g.cut (-2) 6 (by decide)) assumed
  exact lt_asymm h1 (g.cut 6 14 (by decide))

private theorem edge61 (g : Grid p) : p (-65) < p (-31) :=
  g.middle 3 (-31) (-65) (-99) (by decide) (g.cut 3 (-31) (by decide)) (g.cut (-65) (-99) (by decide))

private theorem edge62 (g : Grid p) : p 25 < p (-20) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-20) < p (-65) := g.first (-65) (-20) 25 70 (by decide) assumed (g.cut 25 70 (by decide))
  have h2 : p (-20) < p (-31) := lt_trans h1 (edge61 g)
  have h3 : p (-20) < p (-9) := g.middle 2 (-9) (-20) (-31) (by decide) (g.cut 2 (-9) (by decide)) h2
  exact lt_asymm h3 (g.cut (-9) (-20) (by decide))

private theorem edge63 (g : Grid p) : p (-49) < p (-28) :=
  g.middle (-7) (-28) (-49) (-70) (by decide) (g.cut (-7) (-28) (by decide)) (g.cut (-49) (-70) (by decide))

private theorem edge64 (g : Grid p) : p (-65) < p (-39) :=
  g.middle (-13) (-39) (-65) (-91) (by decide) (g.cut (-13) (-39) (by decide)) (g.cut (-65) (-91) (by decide))

private theorem edge65 (g : Grid p) : p (-26) < p (-17) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-17) < p (-8) := g.middle 1 (-8) (-17) (-26) (by decide) (g.cut 1 (-8) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-8) (-17) (by decide))

private theorem edge66 (g : Grid p) : p 28 < p 18 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 18 < p 8 := g.middle (-2) 8 18 28 (by decide) (g.cut (-2) 8 (by decide)) assumed
  exact lt_asymm h1 (g.cut 8 18 (by decide))

private theorem edge67 (g : Grid p) : p (-62) < p (-37) :=
  g.middle (-12) (-37) (-62) (-87) (by decide) (g.cut (-12) (-37) (by decide)) (g.cut (-62) (-87) (by decide))

private theorem edge68 (g : Grid p) : p (-29) < p (-19) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-19) < p (-9) := g.middle 1 (-9) (-19) (-29) (by decide) (g.cut 1 (-9) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-9) (-19) (by decide))

private theorem edge69 (g : Grid p) : p 32 < p 15 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 22 < p 32 := lt_trans (edge43 g) assumed
  have h2 : p 22 < p 12 := g.middle 2 12 22 32 (by decide) (g.cut 2 12 (by decide)) h1
  exact lt_asymm h2 (g.cut 12 22 (by decide))

private theorem edge70 (g : Grid p) : p (-12) < p (-6) :=
  g.middle 0 (-6) (-12) (-18) (by decide) (g.cut 0 (-6) (by decide)) (g.cut (-12) (-18) (by decide))

private theorem edge71 (g : Grid p) : p (-46) < p (-20) :=
  g.middle 6 (-20) (-46) (-72) (by decide) (g.cut 6 (-20) (by decide)) (g.cut (-46) (-72) (by decide))

private theorem edge72 (g : Grid p) : p 29 < p 19 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 19 < p 9 := g.middle (-1) 9 19 29 (by decide) (g.cut (-1) 9 (by decide)) assumed
  exact lt_asymm h1 (g.cut 9 19 (by decide))

private theorem edge73 (g : Grid p) : p 48 < p 26 :=
  g.middle 4 26 48 70 (by decide) (g.cut 4 26 (by decide)) (g.cut 48 70 (by decide))

private theorem edge74 (g : Grid p) : p (-50) < p (-30) :=
  g.middle (-10) (-30) (-50) (-70) (by decide) (g.cut (-10) (-30) (by decide)) (g.cut (-50) (-70) (by decide))

private theorem edge75 (g : Grid p) : p 38 < p 25 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 25 < p 12 := g.middle (-1) 12 25 38 (by decide) (g.cut (-1) 12 (by decide)) assumed
  exact lt_asymm h1 (g.cut 12 25 (by decide))

private theorem edge76 (g : Grid p) : p 68 < p 38 :=
  g.middle 8 38 68 98 (by decide) (g.cut 8 38 (by decide)) (g.cut 68 98 (by decide))

private theorem edge77 (g : Grid p) : p (-66) < p (-31) :=
  g.middle 4 (-31) (-66) (-101) (by decide) (g.cut 4 (-31) (by decide)) (g.cut (-66) (-101) (by decide))

private theorem edge78 (g : Grid p) : p 26 < p (-20) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-20) < p (-66) := g.first (-66) (-20) 26 72 (by decide) assumed (g.cut 26 72 (by decide))
  have h2 : p (-20) < p (-31) := lt_trans h1 (edge77 g)
  have h3 : p (-20) < p (-9) := g.middle 2 (-9) (-20) (-31) (by decide) (g.cut 2 (-9) (by decide)) h2
  exact lt_asymm h3 (g.cut (-9) (-20) (by decide))

private theorem edge79 (g : Grid p) : p (-20) < p (-14) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-14) < p (-8) := g.middle (-2) (-8) (-14) (-20) (by decide) (g.cut (-2) (-8) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-8) (-14) (by decide))

private theorem edge80 (g : Grid p) : p (-49) < p (-26) :=
  g.middle (-3) (-26) (-49) (-72) (by decide) (g.cut (-3) (-26) (by decide)) (g.cut (-49) (-72) (by decide))

private theorem edge81 (g : Grid p) : p (-66) < p (-39) :=
  g.middle (-12) (-39) (-66) (-93) (by decide) (g.cut (-12) (-39) (by decide)) (g.cut (-66) (-93) (by decide))

private theorem edge82 (g : Grid p) : p (-49) < p (-23) :=
  g.middle 3 (-23) (-49) (-75) (by decide) (g.cut 3 (-23) (by decide)) (g.cut (-49) (-75) (by decide))

private theorem edge83 (g : Grid p) : p (-57) < p (-30) :=
  g.middle (-3) (-30) (-57) (-84) (by decide) (g.cut (-3) (-30) (by decide)) (g.cut (-57) (-84) (by decide))

private theorem edge84 (g : Grid p) : p (-35) < p (-24) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-24) < p (-13) := g.middle (-2) (-13) (-24) (-35) (by decide) (g.cut (-2) (-13) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-13) (-24) (by decide))

private theorem edge85 (g : Grid p) : p (-62) < p (-35) :=
  g.middle (-8) (-35) (-62) (-89) (by decide) (g.cut (-8) (-35) (by decide)) (g.cut (-62) (-89) (by decide))

private theorem edge86 (g : Grid p) : p 50 < p 26 :=
  g.middle 2 26 50 74 (by decide) (g.cut 2 26 (by decide)) (g.cut 50 74 (by decide))

private theorem edge87 (g : Grid p) : p (-60) < p (-32) :=
  g.middle (-4) (-32) (-60) (-88) (by decide) (g.cut (-4) (-32) (by decide)) (g.cut (-60) (-88) (by decide))

private theorem edge88 (g : Grid p) : p (-28) < p (-19) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-19) < p (-10) := g.middle (-1) (-10) (-19) (-28) (by decide) (g.cut (-1) (-10) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-10) (-19) (by decide))

private theorem edge89 (g : Grid p) : p (-51) < p (-30) :=
  g.middle (-9) (-30) (-51) (-72) (by decide) (g.cut (-9) (-30) (by decide)) (g.cut (-51) (-72) (by decide))

private theorem edge90 (g : Grid p) : p (-37) < p (-25) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-25) < p (-13) := g.middle (-1) (-13) (-25) (-37) (by decide) (g.cut (-1) (-13) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-13) (-25) (by decide))

private theorem edge91 (g : Grid p) : p (-49) < p (-27) :=
  g.middle (-5) (-27) (-49) (-71) (by decide) (g.cut (-5) (-27) (by decide)) (g.cut (-49) (-71) (by decide))

private theorem edge92 (g : Grid p) : p 65 < p 28 :=
  g.middle (-9) 28 65 102 (by decide) (g.cut (-9) 28 (by decide)) (g.cut 65 102 (by decide))

private theorem edge93 (g : Grid p) : p (-27) < p 19 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 19 < p 65 := g.first 65 19 (-27) (-73) (by decide) assumed (g.cut (-27) (-73) (by decide))
  have h2 : p 19 < p 28 := lt_trans h1 (edge92 g)
  have h3 : p 19 < p 10 := g.middle 1 10 19 28 (by decide) (g.cut 1 10 (by decide)) h2
  exact lt_asymm h3 (g.cut 10 19 (by decide))

private theorem edge94 (g : Grid p) : p (-61) < p (-32) :=
  g.middle (-3) (-32) (-61) (-90) (by decide) (g.cut (-3) (-32) (by decide)) (g.cut (-61) (-90) (by decide))

private theorem edge95 (g : Grid p) : p (-30) < p (-20) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-20) < p (-10) := g.middle 0 (-10) (-20) (-30) (by decide) (g.cut 0 (-10) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-10) (-20) (by decide))

private theorem edge96 (g : Grid p) : p (-30) < p (-14) :=
  lt_trans (edge95 g) (edge79 g)

private theorem edge97 (g : Grid p) : p (-64) < p (-37) :=
  g.middle (-10) (-37) (-64) (-91) (by decide) (g.cut (-10) (-37) (by decide)) (g.cut (-64) (-91) (by decide))

private theorem edge98 (g : Grid p) : p (-26) < p 14 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 20 < p (-26) := lt_trans (edge10 g) assumed
  have h2 : p 20 < p 66 := g.first 66 20 (-26) (-72) (by decide) h1 (g.cut (-26) (-72) (by decide))
  have h3 : p 20 < p 29 := lt_trans h2 (edge58 g)
  have h4 : p 20 < p 11 := g.middle 2 11 20 29 (by decide) (g.cut 2 11 (by decide)) h3
  exact lt_asymm h4 (g.cut 11 20 (by decide))

private theorem edge99 (g : Grid p) : p (-29) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-49) := g.first (-49) (-39) (-29) (-19) (by decide) assumed (edge68 g)
  have h2 : p (-66) < p (-49) := lt_trans (edge81 g) h1
  have h3 : p (-32) < p (-49) := g.middle (-66) (-49) (-32) (-15) (by decide) h2 (edge19 g)
  have h4 : p (-32) < p (-26) := lt_trans h3 (edge80 g)
  have h5 : p (-20) < p (-26) := g.middle (-32) (-26) (-20) (-14) (by decide) h4 (edge79 g)
  have h6 : p (-20) < p (-17) := lt_trans h5 (edge65 g)
  have h7 : p (-61) < p (-49) := lt_trans (edge94 g) h3
  have h8 : p (-37) < p (-49) := g.middle (-61) (-49) (-37) (-25) (by decide) h7 (edge90 g)
  have h9 : p (-37) < p (-28) := lt_trans h8 (edge63 g)
  have h10 : p (-37) < p (-46) := g.first (-46) (-37) (-28) (-19) (by decide) h9 (edge88 g)
  have h11 : p (-62) < p (-46) := lt_trans (edge67 g) h10
  have h12 : p (-30) < p (-46) := g.middle (-62) (-46) (-30) (-14) (by decide) h11 (edge96 g)
  have h13 : p (-30) < p (-22) := lt_trans h12 (edge9 g)
  have h14 : p (-30) < p (-38) := g.first (-38) (-30) (-22) (-14) (by decide) h13 (edge3 g)
  have h15 : p (-51) < p (-38) := lt_trans (edge89 g) h14
  have h16 : p (-51) < p (-64) := g.first (-64) (-51) (-38) (-25) (by decide) h15 (edge0 g)
  have h17 : p (-51) < p (-37) := lt_trans h16 (edge97 g)
  have h18 : p (-37) < p (-23) := lt_trans h8 (edge82 g)
  have h19 : p (-51) < p (-65) := g.first (-65) (-51) (-37) (-23) (by decide) h17 h18
  have h20 : p (-51) < p (-39) := lt_trans h19 (edge64 g)
  have h21 : p (-39) < p (-27) := lt_trans h1 (edge91 g)
  have h22 : p (-15) < p (-27) := g.last (-51) (-39) (-27) (-15) (by decide) h20 h21
  have h23 : p (-38) < p (-27) := lt_trans (edge55 g) h22
  have h24 : p (-60) < p (-49) := lt_trans (edge87 g) h3
  have h25 : p (-38) < p (-49) := g.middle (-60) (-49) (-38) (-27) (by decide) h24 h23
  have h26 : p (-38) < p (-26) := lt_trans h25 (edge80 g)
  have h27 : p (-50) < p (-38) := lt_trans (edge74 g) h14
  have h28 : p (-50) < p (-62) := g.first (-62) (-50) (-38) (-26) (by decide) h27 h26
  have h29 : p (-50) < p (-35) := lt_trans h28 (edge85 g)
  have h30 : p (-57) < p (-46) := lt_trans (edge83 g) h12
  have h31 : p (-35) < p (-46) := g.middle (-57) (-46) (-35) (-24) (by decide) h30 (edge84 g)
  have h32 : p (-35) < p (-20) := lt_trans h31 (edge71 g)
  have h33 : p (-50) < p (-65) := g.first (-65) (-50) (-35) (-20) (by decide) h29 h32
  have h34 : p (-50) < p (-39) := lt_trans h33 (edge64 g)
  have h35 : p (-39) < p (-28) := lt_trans h1 (edge63 g)
  have h36 : p (-17) < p (-28) := g.last (-50) (-39) (-28) (-17) (by decide) h34 h35
  have h37 : p (-17) < p (-19) := lt_trans h36 (edge88 g)
  have h38 : p (-17) < p (-15) := g.middle (-13) (-15) (-17) (-19) (by decide) (g.cut (-13) (-15) (by decide)) h37
  have h39 : p (-20) < p (-15) := lt_trans h6 h38
  have h40 : p (-30) < p (-25) := lt_trans h14 (edge0 g)
  have h41 : p (-20) < p (-25) := g.middle (-30) (-25) (-20) (-15) (by decide) h40 h39
  have h42 : p (-20) < p 22 := lt_trans h41 (edge46 g)
  have h43 : p 25 < p 22 := lt_trans (edge62 g) h42
  have h44 : p (-20) < p 20 := lt_trans h5 (edge59 g)
  have h45 : p 26 < p 20 := lt_trans (edge78 g) h44
  have h46 : p 26 < p 32 := g.first 32 26 20 14 (by decide) h45 (edge10 g)
  have h47 : p 50 < p 32 := lt_trans (edge86 g) h46
  have h48 : p 50 < p 68 := g.first 68 50 32 14 (by decide) h47 (edge34 g)
  have h49 : p 50 < p 38 := lt_trans h48 (edge76 g)
  have h50 : p (-20) < p 14 := lt_trans h5 (edge98 g)
  have h51 : p 26 < p 14 := lt_trans (edge78 g) h50
  have h52 : p 26 < p 38 := g.middle 50 38 26 14 (by decide) h49 h51
  have h53 : p 48 < p 38 := lt_trans (edge73 g) h52
  have h54 : p 28 < p 38 := g.middle 48 38 28 18 (by decide) h53 (edge66 g)
  have h55 : p 28 < p 25 := lt_trans h54 (edge75 g)
  have h56 : p 19 < p 22 := g.last 28 25 22 19 (by decide) h55 h43
  have h57 : p 19 < p 14 := lt_trans h56 (edge60 g)
  have h58 : p 49 < p 32 := lt_trans (edge57 g) h46
  have h59 : p 49 < p 66 := g.first 66 49 32 15 (by decide) h58 (edge69 g)
  have h60 : p 49 < p 39 := lt_trans h59 (edge56 g)
  have h61 : p 29 < p 39 := g.middle 49 39 29 19 (by decide) h60 (edge72 g)
  have h62 : p (-6) < p 5 := g.first 5 (-6) (-17) (-28) (by decide) (g.cut (-6) (-17) (by decide)) h36
  have h63 : p (-12) < p 5 := lt_trans (edge70 g) h62
  have h64 : p 39 < p 22 := g.last (-12) 5 22 39 (by decide) h63 (g.cut 5 22 (by decide))
  have h65 : p 29 < p 22 := lt_trans h61 h64
  have h66 : p 29 < p 36 := g.first 36 29 22 15 (by decide) h65 (edge43 g)
  have h67 : p 29 < p 24 := lt_trans h66 (edge29 g)
  have h68 : p (-15) < p 19 := lt_trans h22 (edge93 g)
  have h69 : p 24 < p 19 := lt_trans (edge42 g) h68
  have h70 : p 14 < p 19 := g.last 29 24 19 14 (by decide) h67 h69
  exact lt_asymm h57 h70

private theorem edge100 (g : Grid p) : p (-39) < p (-26) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-26) < p (-13) := g.middle 0 (-13) (-26) (-39) (by decide) (g.cut 0 (-13) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-13) (-26) (by decide))

private theorem edge101 (g : Grid p) : p (-26) < p (-18) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-18) < p (-10) := g.middle (-2) (-10) (-18) (-26) (by decide) (g.cut (-2) (-10) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-10) (-18) (by decide))

private theorem edge102 (g : Grid p) : p (-39) < p (-18) :=
  lt_trans (edge100 g) (edge101 g)

private theorem edge103 (g : Grid p) : p (-29) < p (-18) :=
  lt_trans (edge99 g) (edge102 g)

private theorem edge104 (g : Grid p) : p (-68) < p (-40) :=
  g.middle (-12) (-40) (-68) (-96) (by decide) (g.cut (-12) (-40) (by decide)) (g.cut (-68) (-96) (by decide))

private theorem edge105 (g : Grid p) : p (-30) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-40) < p (-50) := g.first (-50) (-40) (-30) (-20) (by decide) assumed (edge95 g)
  have h2 : p (-40) < p (-29) := lt_trans h1 (edge6 g)
  have h3 : p (-40) < p (-51) := g.first (-51) (-40) (-29) (-18) (by decide) h2 (edge103 g)
  have h4 : p (-40) < p (-32) := lt_trans h3 (edge8 g)
  have h5 : p (-24) < p (-32) := g.middle (-40) (-32) (-24) (-16) (by decide) h4 (edge7 g)
  have h6 : p (-68) < p (-50) := lt_trans (edge104 g) h1
  have h7 : p (-32) < p (-50) := g.middle (-68) (-50) (-32) (-14) (by decide) h6 (edge4 g)
  have h8 : p (-32) < p (-24) := lt_trans h7 (edge5 g)
  exact lt_asymm h5 h8

private theorem edge106 (g : Grid p) : p (-53) < p (-40) :=
  lt_trans (edge1 g) (edge105 g)

private theorem edge107 (g : Grid p) : p 50 < p 29 :=
  g.middle 8 29 50 71 (by decide) (g.cut 8 29 (by decide)) (g.cut 50 71 (by decide))

private theorem edge108 (g : Grid p) : p 25 < p (-14) :=
  lt_trans (edge23 g) (edge3 g)

private theorem edge109 (g : Grid p) : p (-64) < p (-29) :=
  g.middle 6 (-29) (-64) (-99) (by decide) (g.cut 6 (-29) (by decide)) (g.cut (-64) (-99) (by decide))

private theorem edge110 (g : Grid p) : p 26 < p (-19) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-19) < p (-64) := g.first (-64) (-19) 26 71 (by decide) assumed (g.cut 26 71 (by decide))
  have h2 : p (-19) < p (-29) := lt_trans h1 (edge109 g)
  have h3 : p (-19) < p (-9) := g.middle 1 (-9) (-19) (-29) (by decide) (g.cut 1 (-9) (by decide)) h2
  exact lt_asymm h3 (g.cut (-9) (-19) (by decide))

private theorem edge111 (g : Grid p) : p 63 < p 26 :=
  g.middle (-11) 26 63 100 (by decide) (g.cut (-11) 26 (by decide)) (g.cut 63 100 (by decide))

private theorem edge112 (g : Grid p) : p 63 < p 18 :=
  lt_trans (edge111 g) (edge12 g)

private theorem edge113 (g : Grid p) : p (-27) < p 18 :=
  g.middle 63 18 (-27) (-72) (by decide) (edge112 g) (g.cut (-27) (-72) (by decide))

private theorem edge114 (g : Grid p) : p 49 < p 25 :=
  g.middle 1 25 49 73 (by decide) (g.cut 1 25 (by decide)) (g.cut 49 73 (by decide))

private theorem edge115 (g : Grid p) : p (-50) < p (-26) :=
  g.middle (-2) (-26) (-50) (-74) (by decide) (g.cut (-2) (-26) (by decide)) (g.cut (-50) (-74) (by decide))

private theorem edge116 (g : Grid p) : p (-68) < p (-38) :=
  g.middle (-8) (-38) (-68) (-98) (by decide) (g.cut (-8) (-38) (by decide)) (g.cut (-68) (-98) (by decide))

private theorem edge117 (g : Grid p) : p 39 < p 26 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 26 < p 13 := g.middle 0 13 26 39 (by decide) (g.cut 0 13 (by decide)) assumed
  exact lt_asymm h1 (g.cut 13 26 (by decide))

private theorem edge118 (g : Grid p) : p (-68) < p (-32) :=
  g.middle 4 (-32) (-68) (-104) (by decide) (g.cut 4 (-32) (by decide)) (g.cut (-68) (-104) (by decide))

private theorem edge119 (g : Grid p) : p 26 < p (-21) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-21) < p (-68) := g.first (-68) (-21) 26 73 (by decide) assumed (g.cut 26 73 (by decide))
  have h2 : p (-21) < p (-32) := lt_trans h1 (edge118 g)
  have h3 : p (-21) < p (-10) := g.middle 1 (-10) (-21) (-32) (by decide) (g.cut 1 (-10) (by decide)) h2
  exact lt_asymm h3 (g.cut (-10) (-21) (by decide))

private theorem edge120 (g : Grid p) : p (-21) < p (-14) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-14) < p (-7) := g.middle 0 (-7) (-14) (-21) (by decide) (g.cut 0 (-7) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-7) (-14) (by decide))

private theorem edge121 (g : Grid p) : p 26 < p (-14) :=
  lt_trans (edge119 g) (edge120 g)

private theorem edge122 (g : Grid p) : p 67 < p 29 :=
  g.middle (-9) 29 67 105 (by decide) (g.cut (-9) 29 (by decide)) (g.cut 67 105 (by decide))

private theorem edge123 (g : Grid p) : p (-27) < p 20 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 20 < p 67 := g.first 67 20 (-27) (-74) (by decide) assumed (g.cut (-27) (-74) (by decide))
  have h2 : p 20 < p 29 := lt_trans h1 (edge122 g)
  have h3 : p 20 < p 11 := g.middle 2 11 20 29 (by decide) (g.cut 2 11 (by decide)) h2
  exact lt_asymm h3 (g.cut 11 20 (by decide))

private theorem edge124 (g : Grid p) : p (-51) < p (-29) :=
  g.middle (-7) (-29) (-51) (-73) (by decide) (g.cut (-7) (-29) (by decide)) (g.cut (-51) (-73) (by decide))

private theorem edge125 (g : Grid p) : p (-51) < p (-39) :=
  lt_trans (edge124 g) (edge99 g)

private theorem edge126 (g : Grid p) : p (-62) < p (-26) :=
  g.middle 10 (-26) (-62) (-98) (by decide) (g.cut 10 (-26) (by decide)) (g.cut (-62) (-98) (by decide))

private theorem edge127 (g : Grid p) : p (-62) < p (-18) :=
  lt_trans (edge126 g) (edge101 g)

private theorem edge128 (g : Grid p) : p 26 < p (-18) :=
  g.middle (-62) (-18) 26 70 (by decide) (edge127 g) (g.cut 26 70 (by decide))

private theorem edge129 (g : Grid p) : p (-48) < p (-26) :=
  g.middle (-4) (-26) (-48) (-70) (by decide) (g.cut (-4) (-26) (by decide)) (g.cut (-48) (-70) (by decide))

private theorem edge130 (g : Grid p) : p (-69) < p (-29) :=
  g.middle 11 (-29) (-69) (-109) (by decide) (g.cut 11 (-29) (by decide)) (g.cut (-69) (-109) (by decide))

private theorem edge131 (g : Grid p) : p (-29) < p (-20) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-20) < p (-11) := g.middle (-2) (-11) (-20) (-29) (by decide) (g.cut (-2) (-11) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-11) (-20) (by decide))

private theorem edge132 (g : Grid p) : p (-69) < p (-20) :=
  lt_trans (edge130 g) (edge131 g)

private theorem edge133 (g : Grid p) : p 29 < p (-20) :=
  g.middle (-69) (-20) 29 78 (by decide) (edge132 g) (g.cut 29 78 (by decide))

private theorem edge134 (g : Grid p) : p (-25) < p (-17) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-17) < p (-9) := g.middle (-1) (-9) (-17) (-25) (by decide) (g.cut (-1) (-9) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-9) (-17) (by decide))

private theorem edge135 (g : Grid p) : p (-37) < p (-17) :=
  lt_trans (edge90 g) (edge134 g)

private theorem edge136 (g : Grid p) : p 60 < p 24 :=
  g.middle (-12) 24 60 96 (by decide) (g.cut (-12) 24 (by decide)) (g.cut 60 96 (by decide))

private theorem edge137 (g : Grid p) : p 24 < p 16 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 16 < p 8 := g.middle 0 8 16 24 (by decide) (g.cut 0 8 (by decide)) assumed
  exact lt_asymm h1 (g.cut 8 16 (by decide))

private theorem edge138 (g : Grid p) : p 60 < p 16 :=
  lt_trans (edge136 g) (edge137 g)

private theorem edge139 (g : Grid p) : p (-28) < p 16 :=
  g.middle 60 16 (-28) (-72) (by decide) (edge138 g) (g.cut (-28) (-72) (by decide))

private theorem edge140 (g : Grid p) : p 64 < p 38 :=
  g.middle 12 38 64 90 (by decide) (g.cut 12 38 (by decide)) (g.cut 64 90 (by decide))

private theorem edge141 (g : Grid p) : p (-28) < p (-18) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-18) < p (-8) := g.middle 2 (-8) (-18) (-28) (by decide) (g.cut 2 (-8) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-8) (-18) (by decide))

private theorem edge142 (g : Grid p) : p (-50) < p (-39) :=
  lt_trans (edge6 g) (edge99 g)

private theorem edge143 (g : Grid p) : p 64 < p 28 :=
  g.middle (-8) 28 64 100 (by decide) (g.cut (-8) 28 (by decide)) (g.cut 64 100 (by decide))

private theorem edge144 (g : Grid p) : p (-26) < p 19 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 19 < p 64 := g.first 64 19 (-26) (-71) (by decide) assumed (g.cut (-26) (-71) (by decide))
  have h2 : p 19 < p 28 := lt_trans h1 (edge143 g)
  have h3 : p 19 < p 10 := g.middle 1 10 19 28 (by decide) (g.cut 1 10 (by decide)) h2
  exact lt_asymm h3 (g.cut 10 19 (by decide))

private theorem edge145 (g : Grid p) : p (-37) < p (-24) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-24) < p (-11) := g.middle 2 (-11) (-24) (-37) (by decide) (g.cut 2 (-11) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-11) (-24) (by decide))

private theorem edge146 (g : Grid p) : p 24 < p (-14) :=
  lt_trans (edge41 g) (edge3 g)

private theorem edge147 (g : Grid p) : p (-61) < p (-37) :=
  g.middle (-13) (-37) (-61) (-85) (by decide) (g.cut (-13) (-37) (by decide)) (g.cut (-61) (-85) (by decide))

private theorem edge148 (g : Grid p) : p (-38) < p (-17) :=
  lt_trans (edge0 g) (edge134 g)

private theorem edge149 (g : Grid p) : p 32 < p (-17) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-17) < p (-66) := g.first (-66) (-17) 32 81 (by decide) assumed (g.cut 32 81 (by decide))
  have h2 : p (-17) < p (-39) := lt_trans h1 (edge81 g)
  have h3 : p (-26) < p (-39) := lt_trans (edge65 g) h2
  have h4 : p (-26) < p (-13) := g.middle 0 (-13) (-26) (-39) (by decide) (g.cut 0 (-13) (by decide)) h3
  exact lt_asymm h4 (g.cut (-13) (-26) (by decide))

private theorem edge150 (g : Grid p) : p (-63) < p (-38) :=
  g.middle (-13) (-38) (-63) (-88) (by decide) (g.cut (-13) (-38) (by decide)) (g.cut (-63) (-88) (by decide))

private theorem edge151 (g : Grid p) : p (-28) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-17) < p (-28) := g.last (-50) (-39) (-28) (-17) (by decide) (edge142 g) assumed
  have h2 : p (-37) < p (-28) := lt_trans (edge135 g) h1
  have h3 : p (-37) < p (-46) := g.first (-46) (-37) (-28) (-19) (by decide) h2 (edge88 g)
  have h4 : p (-62) < p (-46) := lt_trans (edge67 g) h3
  have h5 : p (-30) < p (-46) := g.middle (-62) (-46) (-30) (-14) (by decide) h4 (edge96 g)
  have h6 : p (-30) < p (-22) := lt_trans h5 (edge9 g)
  have h7 : p (-30) < p (-38) := g.first (-38) (-30) (-22) (-14) (by decide) h6 (edge3 g)
  have h8 : p (-30) < p (-25) := lt_trans h7 (edge0 g)
  have h9 : p (-50) < p (-61) := g.first (-61) (-50) (-39) (-28) (by decide) (edge142 g) assumed
  have h10 : p (-50) < p (-37) := lt_trans h9 (edge147 g)
  have h11 : p (-50) < p (-63) := g.first (-63) (-50) (-37) (-24) (by decide) h10 (edge145 g)
  have h12 : p (-50) < p (-38) := lt_trans h11 (edge150 g)
  have h13 : p (-38) < p (-28) := lt_trans (edge148 g) h1
  have h14 : p (-38) < p (-48) := g.first (-48) (-38) (-28) (-18) (by decide) h13 (edge141 g)
  have h15 : p (-38) < p (-26) := lt_trans h14 (edge129 g)
  have h16 : p (-14) < p (-26) := g.last (-50) (-38) (-26) (-14) (by decide) h12 h15
  have h17 : p (-17) < p (-19) := lt_trans h1 (edge88 g)
  have h18 : p (-17) < p (-15) := g.middle (-13) (-15) (-17) (-19) (by decide) (g.cut (-13) (-15) (by decide)) h17
  have h19 : p (-26) < p (-15) := lt_trans (edge65 g) h18
  have h20 : p (-14) < p (-15) := lt_trans h16 h19
  have h21 : p (-20) < p (-15) := lt_trans (edge79 g) h20
  have h22 : p (-20) < p (-25) := g.middle (-30) (-25) (-20) (-15) (by decide) h8 h21
  have h23 : p (-20) < p 22 := lt_trans h22 (edge46 g)
  have h24 : p 29 < p 22 := lt_trans (edge133 g) h23
  have h25 : p 29 < p 36 := g.first 36 29 22 15 (by decide) h24 (edge43 g)
  have h26 : p 29 < p 24 := lt_trans h25 (edge29 g)
  have h27 : p (-14) < p 19 := lt_trans h16 (edge144 g)
  have h28 : p 24 < p 19 := lt_trans (edge146 g) h27
  have h29 : p 14 < p 19 := g.last 29 24 19 14 (by decide) h26 h28
  have h30 : p 22 < p 19 := lt_trans (edge60 g) h29
  have h31 : p (-14) < p 20 := lt_trans h16 (edge59 g)
  have h32 : p 26 < p 20 := lt_trans (edge121 g) h31
  have h33 : p 26 < p 32 := g.first 32 26 20 14 (by decide) h32 (edge10 g)
  have h34 : p 48 < p 32 := lt_trans (edge73 g) h33
  have h35 : p (-17) < p 16 := lt_trans h1 (edge139 g)
  have h36 : p 32 < p 16 := lt_trans (edge149 g) h35
  have h37 : p 48 < p 64 := g.first 64 48 32 16 (by decide) h34 h36
  have h38 : p 48 < p 38 := lt_trans h37 (edge140 g)
  have h39 : p 28 < p 38 := g.middle 48 38 28 18 (by decide) h38 (edge66 g)
  have h40 : p 28 < p 25 := lt_trans h39 (edge75 g)
  have h41 : p 25 < p 22 := lt_trans (edge62 g) h23
  have h42 : p 19 < p 22 := g.last 28 25 22 19 (by decide) h40 h41
  exact lt_asymm h30 h42

private theorem edge152 (g : Grid p) : p (-28) < p (-26) :=
  lt_trans (edge151 g) (edge100 g)

private theorem edge153 (g : Grid p) : p 35 < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 24 < p 35 := lt_trans (edge41 g) assumed
  have h2 : p 24 < p 13 := g.middle 2 13 24 35 (by decide) (g.cut 2 13 (by decide)) h1
  exact lt_asymm h2 (g.cut 13 24 (by decide))

private theorem edge154 (g : Grid p) : p (-39) < p 19 :=
  lt_trans (edge100 g) (edge144 g)

private theorem edge155 (g : Grid p) : p 51 < p 28 :=
  g.middle 5 28 51 74 (by decide) (g.cut 5 28 (by decide)) (g.cut 51 74 (by decide))

private theorem edge156 (g : Grid p) : p (-11) < p (-5) :=
  g.middle 1 (-5) (-11) (-17) (by decide) (g.cut 1 (-5) (by decide)) (g.cut (-11) (-17) (by decide))

private theorem edge157 (g : Grid p) : p 12 < p 6 :=
  g.middle 0 6 12 18 (by decide) (g.cut 0 6 (by decide)) (g.cut 12 18 (by decide))

private theorem edge158 (g : Grid p) : p 67 < p 33 :=
  g.middle (-1) 33 67 101 (by decide) (g.cut (-1) 33 (by decide)) (g.cut 67 101 (by decide))

private theorem edge159 (g : Grid p) : p (-68) < p (-31) :=
  g.middle 6 (-31) (-68) (-105) (by decide) (g.cut 6 (-31) (by decide)) (g.cut (-68) (-105) (by decide))

private theorem edge160 (g : Grid p) : p 28 < p (-20) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-20) < p (-68) := g.first (-68) (-20) 28 76 (by decide) assumed (g.cut 28 76 (by decide))
  have h2 : p (-20) < p (-31) := lt_trans h1 (edge159 g)
  have h3 : p (-20) < p (-9) := g.middle 2 (-9) (-20) (-31) (by decide) (g.cut 2 (-9) (by decide)) h2
  exact lt_asymm h3 (g.cut (-9) (-20) (by decide))

private theorem edge161 (g : Grid p) : p 68 < p 31 :=
  g.middle (-6) 31 68 105 (by decide) (g.cut (-6) 31 (by decide)) (g.cut 68 105 (by decide))

private theorem edge162 (g : Grid p) : p (-26) < p 21 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 21 < p 68 := g.first 68 21 (-26) (-73) (by decide) assumed (g.cut (-26) (-73) (by decide))
  have h2 : p 21 < p 31 := lt_trans h1 (edge161 g)
  have h3 : p 21 < p 11 := g.middle 1 11 21 31 (by decide) (g.cut 1 11 (by decide)) h2
  exact lt_asymm h3 (g.cut 11 21 (by decide))

private theorem edge163 (g : Grid p) : p 12 < p 5 :=
  g.middle (-2) 5 12 19 (by decide) (g.cut (-2) 5 (by decide)) (g.cut 12 19 (by decide))

private theorem edge164 (g : Grid p) : p 31 < p 21 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 21 < p 11 := g.middle 1 11 21 31 (by decide) (g.cut 1 11 (by decide)) assumed
  exact lt_asymm h1 (g.cut 11 21 (by decide))

private theorem edge165 (g : Grid p) : p 53 < p 30 :=
  g.middle 7 30 53 76 (by decide) (g.cut 7 30 (by decide)) (g.cut 53 76 (by decide))

private theorem edge166 (g : Grid p) : p (-39) < p 20 :=
  lt_trans (edge100 g) (edge59 g)

private theorem edge167 (g : Grid p) : p 69 < p 41 :=
  g.middle 13 41 69 97 (by decide) (g.cut 13 41 (by decide)) (g.cut 69 97 (by decide))

private theorem edge168 (g : Grid p) : p (-12) < p (-5) :=
  g.middle 2 (-5) (-12) (-19) (by decide) (g.cut 2 (-5) (by decide)) (g.cut (-12) (-19) (by decide))

private theorem edge169 (g : Grid p) : p 33 < p 15 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 22 < p 33 := lt_trans (edge43 g) assumed
  have h2 : p 22 < p 11 := g.middle 0 11 22 33 (by decide) (g.cut 0 11 (by decide)) h1
  exact lt_asymm h2 (g.cut 11 22 (by decide))

private theorem edge170 (g : Grid p) : p (-67) < p (-31) :=
  g.middle 5 (-31) (-67) (-103) (by decide) (g.cut 5 (-31) (by decide)) (g.cut (-67) (-103) (by decide))

private theorem edge171 (g : Grid p) : p 27 < p (-20) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-20) < p (-67) := g.first (-67) (-20) 27 74 (by decide) assumed (g.cut 27 74 (by decide))
  have h2 : p (-20) < p (-31) := lt_trans h1 (edge170 g)
  have h3 : p (-20) < p (-9) := g.middle 2 (-9) (-20) (-31) (by decide) (g.cut 2 (-9) (by decide)) h2
  exact lt_asymm h3 (g.cut (-9) (-20) (by decide))

private theorem edge172 (g : Grid p) : p (-39) < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p (-26) := lt_trans assumed (edge100 g)
  have h2 : p (-32) < p (-26) := lt_trans (edge2 g) h1
  have h3 : p (-20) < p (-26) := g.middle (-32) (-26) (-20) (-14) (by decide) h2 (edge79 g)
  have h4 : p (-20) < p 21 := lt_trans h3 (edge162 g)
  have h5 : p 28 < p 21 := lt_trans (edge160 g) h4
  have h6 : p 28 < p 35 := g.first 35 28 21 14 (by decide) h5 (edge33 g)
  have h7 : p 28 < p 24 := lt_trans h6 (edge54 g)
  have h8 : p (-22) < p 20 := lt_trans assumed (edge166 g)
  have h9 : p 24 < p 20 := lt_trans (edge41 g) h8
  have h10 : p 16 < p 20 := g.last 28 24 20 16 (by decide) h7 h9
  have h11 : p 16 < p 14 := lt_trans h10 (edge10 g)
  have h12 : p 23 < p 14 := lt_trans (edge11 g) h11
  have h13 : p (-20) < p 20 := lt_trans h3 (edge59 g)
  have h14 : p 26 < p 20 := lt_trans (edge78 g) h13
  have h15 : p 26 < p 32 := g.first 32 26 20 14 (by decide) h14 (edge10 g)
  have h16 : p 49 < p 32 := lt_trans (edge57 g) h15
  have h17 : p 49 < p 66 := g.first 66 49 32 15 (by decide) h16 (edge69 g)
  have h18 : p 49 < p 39 := lt_trans h17 (edge56 g)
  have h19 : p 29 < p 39 := g.middle 49 39 29 19 (by decide) h18 (edge72 g)
  have h20 : p (-5) < p 12 := g.first 12 (-5) (-22) (-39) (by decide) (g.cut (-5) (-22) (by decide)) assumed
  have h21 : p (-5) < p 5 := lt_trans h20 (edge163 g)
  have h22 : p (-12) < p 5 := lt_trans (edge168 g) h21
  have h23 : p 39 < p 22 := g.last (-12) 5 22 39 (by decide) h22 (g.cut 5 22 (by decide))
  have h24 : p 29 < p 22 := lt_trans h19 h23
  have h25 : p 29 < p 36 := g.first 36 29 22 15 (by decide) h24 (edge43 g)
  have h26 : p 29 < p 24 := lt_trans h25 (edge29 g)
  have h27 : p (-22) < p 19 := lt_trans assumed (edge154 g)
  have h28 : p 24 < p 19 := lt_trans (edge41 g) h27
  have h29 : p 14 < p 19 := g.last 29 24 19 14 (by decide) h26 h28
  have h30 : p 23 < p 19 := lt_trans h12 h29
  have h31 : p 50 < p 32 := lt_trans (edge86 g) h15
  have h32 : p 50 < p 68 := g.first 68 50 32 14 (by decide) h31 (edge34 g)
  have h33 : p 50 < p 40 := lt_trans h32 (edge39 g)
  have h34 : p 30 < p 40 := g.middle 50 40 30 20 (by decide) h33 (edge35 g)
  have h35 : p 53 < p 40 := lt_trans (edge165 g) h34
  have h36 : p (-20) < p 14 := lt_trans h3 (edge98 g)
  have h37 : p 27 < p 14 := lt_trans (edge171 g) h36
  have h38 : p 27 < p 40 := g.middle 53 40 27 14 (by decide) h35 h37
  have h39 : p (-5) < p 6 := lt_trans h20 (edge157 g)
  have h40 : p (-11) < p 6 := lt_trans (edge156 g) h39
  have h41 : p 40 < p 23 := g.last (-11) 6 23 40 (by decide) h40 (g.cut 6 23 (by decide))
  have h42 : p 27 < p 23 := lt_trans h38 h41
  have h43 : p 27 < p 31 := g.first 31 27 23 19 (by decide) h42 h30
  have h44 : p 51 < p 35 := lt_trans (edge155 g) h6
  have h45 : p 35 < p 19 := lt_trans (edge153 g) h27
  have h46 : p 51 < p 67 := g.first 67 51 35 19 (by decide) h44 h45
  have h47 : p 51 < p 33 := lt_trans h46 (edge158 g)
  have h48 : p 51 < p 69 := g.first 69 51 33 15 (by decide) h47 (edge169 g)
  have h49 : p 51 < p 41 := lt_trans h48 (edge167 g)
  have h50 : p 31 < p 41 := g.middle 51 41 31 21 (by decide) h49 (edge164 g)
  have h51 : p 27 < p 41 := lt_trans h43 h50
  have h52 : p 27 < p 13 := g.middle (-1) 13 27 41 (by decide) (g.cut (-1) 13 (by decide)) h51
  exact lt_asymm h52 (g.cut 13 27 (by decide))

private theorem edge173 (g : Grid p) : p (-29) < p (-22) :=
  lt_trans (edge99 g) (edge172 g)

private theorem edge174 (g : Grid p) : p (-29) < p (-36) :=
  g.first (-36) (-29) (-22) (-15) (by decide) (edge173 g) (edge18 g)

private theorem edge175 (g : Grid p) : p (-36) < p (-24) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-24) < p (-12) := g.middle 0 (-12) (-24) (-36) (by decide) (g.cut 0 (-12) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-12) (-24) (by decide))

private theorem edge176 (g : Grid p) : p (-29) < p (-24) :=
  lt_trans (edge174 g) (edge175 g)

private theorem edge177 (g : Grid p) : p 39 < p 32 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 32 < p 26 := lt_trans assumed (edge117 g)
  have h2 : p 20 < p 26 := g.middle 32 26 20 14 (by decide) h1 (edge10 g)
  have h3 : p 20 < p (-19) := lt_trans h2 (edge110 g)
  have h4 : p (-25) < p (-19) := lt_trans (edge31 g) h3
  have h5 : p 20 < p (-20) := lt_trans h2 (edge78 g)
  have h6 : p (-26) < p (-20) := lt_trans (edge59 g) h5
  have h7 : p (-26) < p (-32) := g.first (-32) (-26) (-20) (-14) (by decide) h6 (edge79 g)
  have h8 : p (-50) < p (-32) := lt_trans (edge115 g) h7
  have h9 : p (-50) < p (-68) := g.first (-68) (-50) (-32) (-14) (by decide) h8 (edge4 g)
  have h10 : p (-50) < p (-38) := lt_trans h9 (edge116 g)
  have h11 : p 20 < p (-14) := lt_trans h2 (edge121 g)
  have h12 : p (-26) < p (-14) := lt_trans (edge59 g) h11
  have h13 : p (-26) < p (-38) := g.middle (-50) (-38) (-26) (-14) (by decide) h10 h12
  have h14 : p (-26) < p (-25) := lt_trans h13 (edge0 g)
  have h15 : p (-28) < p (-25) := lt_trans (edge152 g) h14
  have h16 : p (-39) < p (-32) := lt_trans (edge100 g) h7
  have h17 : p 20 < p (-18) := lt_trans h2 (edge128 g)
  have h18 : p (-25) < p (-18) := lt_trans (edge31 g) h17
  have h19 : p (-25) < p (-32) := g.middle (-39) (-32) (-25) (-18) (by decide) h16 h18
  have h20 : p (-25) < p (-22) := lt_trans h19 (edge2 g)
  have h21 : p (-19) < p (-22) := g.last (-28) (-25) (-22) (-19) (by decide) h15 h20
  have h22 : p (-19) < p (-14) := lt_trans h21 (edge3 g)
  have h23 : p (-19) < p (-24) := g.middle (-29) (-24) (-19) (-14) (by decide) (edge176 g) h22
  have h24 : p (-25) < p (-24) := lt_trans h4 h23
  have h25 : p (-26) < p (-27) := g.first (-27) (-26) (-25) (-24) (by decide) h14 h24
  have h26 : p (-27) < p (-19) := lt_trans (edge123 g) h3
  have h27 : p (-19) < p (-15) := lt_trans h21 (edge18 g)
  have h28 : p (-27) < p (-15) := lt_trans h26 h27
  have h29 : p (-27) < p (-39) := g.middle (-51) (-39) (-27) (-15) (by decide) (edge125 g) h28
  have h30 : p (-27) < p (-26) := lt_trans h29 (edge100 g)
  exact lt_asymm h25 h30

private theorem edge178 (g : Grid p) : p 66 < p 27 :=
  g.middle (-12) 27 66 105 (by decide) (g.cut (-12) 27 (by decide)) (g.cut 66 105 (by decide))

private theorem edge179 (g : Grid p) : p 27 < p 18 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 18 < p 9 := g.middle 0 9 18 27 (by decide) (g.cut 0 9 (by decide)) assumed
  exact lt_asymm h1 (g.cut 9 18 (by decide))

private theorem edge180 (g : Grid p) : p 66 < p 18 :=
  lt_trans (edge178 g) (edge179 g)

private theorem edge181 (g : Grid p) : p (-30) < p 18 :=
  g.middle 66 18 (-30) (-78) (by decide) (edge180 g) (g.cut (-30) (-78) (by decide))

private theorem edge182 (g : Grid p) : p 62 < p 26 :=
  g.middle (-10) 26 62 98 (by decide) (g.cut (-10) 26 (by decide)) (g.cut 62 98 (by decide))

private theorem edge183 (g : Grid p) : p (-26) < p 18 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 18 < p 62 := g.first 62 18 (-26) (-70) (by decide) assumed (g.cut (-26) (-70) (by decide))
  have h2 : p 18 < p 26 := lt_trans h1 (edge182 g)
  have h3 : p 18 < p 10 := g.middle 2 10 18 26 (by decide) (g.cut 2 10 (by decide)) h2
  exact lt_asymm h3 (g.cut 10 18 (by decide))

private theorem edge184 (g : Grid p) : p 29 < p 39 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 39 < p 49 := g.first 49 39 29 19 (by decide) assumed (edge72 g)
  have h2 : p 66 < p 49 := lt_trans (edge56 g) h1
  have h3 : p 32 < p 49 := g.middle 66 49 32 15 (by decide) h2 (edge69 g)
  have h4 : p 32 < p 25 := lt_trans h3 (edge114 g)
  have h5 : p 18 < p 25 := g.last 39 32 25 18 (by decide) (edge177 g) h4
  have h6 : p 18 < p (-22) := lt_trans h5 (edge23 g)
  have h7 : p (-30) < p (-22) := lt_trans (edge181 g) h6
  have h8 : p (-30) < p (-38) := g.first (-38) (-30) (-22) (-14) (by decide) h7 (edge3 g)
  have h9 : p (-50) < p (-38) := lt_trans (edge74 g) h8
  have h10 : p 18 < p (-14) := lt_trans h5 (edge108 g)
  have h11 : p (-26) < p (-14) := lt_trans (edge183 g) h10
  have h12 : p (-26) < p (-38) := g.middle (-50) (-38) (-26) (-14) (by decide) h9 h11
  have h13 : p (-26) < p (-25) := lt_trans h12 (edge0 g)
  have h14 : p 18 < p (-15) := lt_trans h5 (edge24 g)
  have h15 : p (-27) < p (-15) := lt_trans (edge113 g) h14
  have h16 : p (-27) < p (-39) := g.middle (-51) (-39) (-27) (-15) (by decide) (edge125 g) h15
  have h17 : p (-27) < p (-26) := lt_trans h16 (edge100 g)
  have h18 : p (-24) < p (-25) := g.last (-27) (-26) (-25) (-24) (by decide) h17 h13
  have h19 : p 32 < p 26 := lt_trans h3 (edge57 g)
  have h20 : p 20 < p 26 := g.middle 32 26 20 14 (by decide) h19 (edge10 g)
  have h21 : p 20 < p (-19) := lt_trans h20 (edge110 g)
  have h22 : p (-25) < p (-19) := lt_trans (edge31 g) h21
  have h23 : p (-24) < p (-19) := lt_trans h18 h22
  have h24 : p (-14) < p (-19) := g.last (-29) (-24) (-19) (-14) (by decide) (edge176 g) h23
  have h25 : p (-28) < p (-25) := lt_trans (edge152 g) h13
  have h26 : p (-25) < p 26 := lt_trans (edge31 g) h20
  have h27 : p 26 < p (-22) := lt_trans (edge12 g) h6
  have h28 : p (-25) < p (-22) := lt_trans h26 h27
  have h29 : p (-19) < p (-22) := g.last (-28) (-25) (-22) (-19) (by decide) h25 h28
  have h30 : p (-19) < p (-14) := lt_trans h29 (edge3 g)
  exact lt_asymm h24 h30

private theorem edge185 (g : Grid p) : p 50 < p 39 :=
  lt_trans (edge107 g) (edge184 g)

private theorem edge186 (g : Grid p) : p (-27) < p 14 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 20 < p (-27) := lt_trans (edge10 g) assumed
  have h2 : p 20 < p 67 := g.first 67 20 (-27) (-74) (by decide) h1 (g.cut (-27) (-74) (by decide))
  have h3 : p 20 < p 29 := lt_trans h2 (edge122 g)
  have h4 : p 20 < p 11 := g.middle 2 11 20 29 (by decide) (g.cut 2 11 (by decide)) h3
  exact lt_asymm h4 (g.cut 11 20 (by decide))

private theorem edge187 (g : Grid p) : p 29 < p 32 :=
  lt_trans (edge184 g) (edge177 g)

private theorem edge188 (g : Grid p) : p 50 < p 32 :=
  lt_trans (edge107 g) (edge187 g)

private theorem edge189 (g : Grid p) : p 50 < p 68 :=
  g.first 68 50 32 14 (by decide) (edge188 g) (edge34 g)

private theorem edge190 (g : Grid p) : p 50 < p 38 :=
  lt_trans (edge189 g) (edge76 g)

private theorem edge191 (g : Grid p) : p (-56) < p (-22) :=
  g.middle 12 (-22) (-56) (-90) (by decide) (g.cut 12 (-22) (by decide)) (g.cut (-56) (-90) (by decide))

private theorem edge192 (g : Grid p) : p (-56) < p (-14) :=
  lt_trans (edge191 g) (edge3 g)

private theorem edge193 (g : Grid p) : p 28 < p (-14) :=
  g.middle (-56) (-14) 28 70 (by decide) (edge192 g) (g.cut 28 70 (by decide))

private theorem edge194 (g : Grid p) : p (-34) < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p (-10) := g.middle 2 (-10) (-22) (-34) (by decide) (g.cut 2 (-10) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-10) (-22) (by decide))

private theorem edge195 (g : Grid p) : p (-28) < p (-22) :=
  lt_trans (edge151 g) (edge172 g)

private theorem edge196 (g : Grid p) : p (-25) < p (-16) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-16) < p (-7) := g.middle 2 (-7) (-16) (-25) (by decide) (g.cut 2 (-7) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-7) (-16) (by decide))

private theorem edge197 (g : Grid p) : p 39 < p (-19) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 26 < p 39 := lt_trans (edge110 g) assumed
  have h2 : p 26 < p 13 := g.middle 0 13 26 39 (by decide) (g.cut 0 13 (by decide)) h1
  exact lt_asymm h2 (g.cut 13 26 (by decide))

private theorem edge198 (g : Grid p) : p 68 < p 32 :=
  g.middle (-4) 32 68 104 (by decide) (g.cut (-4) 32 (by decide)) (g.cut 68 104 (by decide))

private theorem edge199 (g : Grid p) : p (-24) < p 22 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 22 < p 68 := g.first 68 22 (-24) (-70) (by decide) assumed (g.cut (-24) (-70) (by decide))
  have h2 : p 22 < p 32 := lt_trans h1 (edge198 g)
  have h3 : p 22 < p 12 := g.middle 2 12 22 32 (by decide) (g.cut 2 12 (by decide)) h2
  exact lt_asymm h3 (g.cut 12 22 (by decide))

private theorem edge200 (g : Grid p) : p (-58) < p (-30) :=
  g.middle (-2) (-30) (-58) (-86) (by decide) (g.cut (-2) (-30) (by decide)) (g.cut (-58) (-86) (by decide))

private theorem edge201 (g : Grid p) : p 39 < p 22 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 5 < p (-12) := g.first (-12) 5 22 39 (by decide) (g.cut 5 22 (by decide)) assumed
  have h2 : p (-46) < p (-29) := g.last 5 (-12) (-29) (-46) (by decide) h1 (g.cut (-12) (-29) (by decide))
  have h3 : p 22 < p (-19) := lt_trans assumed (edge197 g)
  have h4 : p (-24) < p (-19) := lt_trans (edge199 g) h3
  have h5 : p (-29) < p (-34) := g.first (-34) (-29) (-24) (-19) (by decide) (edge176 g) h4
  have h6 : p (-46) < p (-34) := lt_trans h2 h5
  have h7 : p (-46) < p (-58) := g.first (-58) (-46) (-34) (-22) (by decide) h6 (edge194 g)
  have h8 : p (-46) < p (-30) := lt_trans h7 (edge200 g)
  have h9 : p (-46) < p (-62) := g.first (-62) (-46) (-30) (-14) (by decide) h8 (edge96 g)
  have h10 : p (-46) < p (-37) := lt_trans h9 (edge67 g)
  have h11 : p (-28) < p (-37) := g.middle (-46) (-37) (-28) (-19) (by decide) h10 (edge88 g)
  have h12 : p (-28) < p (-25) := lt_trans h11 (edge90 g)
  have h13 : p (-14) < p (-19) := g.last (-29) (-24) (-19) (-14) (by decide) (edge176 g) h4
  have h14 : p (-22) < p (-19) := lt_trans (edge3 g) h13
  have h15 : p (-22) < p (-25) := g.middle (-28) (-25) (-22) (-19) (by decide) h12 h14
  have h16 : p (-22) < p (-16) := lt_trans h15 (edge196 g)
  have h17 : p (-28) < p (-34) := g.first (-34) (-28) (-22) (-16) (by decide) (edge195 g) h16
  have h18 : p (-34) < p (-25) := lt_trans (edge194 g) h15
  have h19 : p (-34) < p (-43) := g.first (-43) (-34) (-25) (-16) (by decide) h18 (edge196 g)
  have h20 : p (-28) < p (-43) := lt_trans h17 h19
  have h21 : p (-28) < p (-13) := g.middle 2 (-13) (-28) (-43) (by decide) (g.cut 2 (-13) (by decide)) h20
  exact lt_asymm h21 (g.cut (-13) (-28) (by decide))

private theorem edge202 (g : Grid p) : p 29 < p 22 :=
  lt_trans (edge184 g) (edge201 g)

private theorem edge203 (g : Grid p) : p 29 < p 36 :=
  g.first 36 29 22 15 (by decide) (edge202 g) (edge43 g)

private theorem edge204 (g : Grid p) : p 29 < p 24 :=
  lt_trans (edge203 g) (edge29 g)

private theorem edge205 (g : Grid p) : p 61 < p 25 :=
  g.middle (-11) 25 61 97 (by decide) (g.cut (-11) 25 (by decide)) (g.cut 61 97 (by decide))

private theorem edge206 (g : Grid p) : p 25 < p 17 := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p 17 < p 9 := g.middle 1 9 17 25 (by decide) (g.cut 1 9 (by decide)) assumed
  exact lt_asymm h1 (g.cut 9 17 (by decide))

private theorem edge207 (g : Grid p) : p 61 < p 17 :=
  lt_trans (edge205 g) (edge206 g)

private theorem edge208 (g : Grid p) : p (-27) < p 17 :=
  g.middle 61 17 (-27) (-71) (by decide) (edge207 g) (g.cut (-27) (-71) (by decide))

private theorem edge209 (g : Grid p) : p (-27) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-14) < p (-27) := g.last (-53) (-40) (-27) (-14) (by decide) (edge106 g) assumed
  have h2 : p (-14) < p 19 := lt_trans h1 (edge93 g)
  have h3 : p 24 < p 19 := lt_trans (edge146 g) h2
  have h4 : p 14 < p 19 := g.last 29 24 19 14 (by decide) (edge204 g) h3
  have h5 : p 22 < p 19 := lt_trans (edge60 g) h4
  have h6 : p (-14) < p 18 := lt_trans h1 (edge113 g)
  have h7 : p 25 < p 18 := lt_trans (edge108 g) h6
  have h8 : p 25 < p 32 := g.middle 39 32 25 18 (by decide) (edge177 g) h7
  have h9 : p 25 < p 22 := lt_trans h8 (edge50 g)
  have h10 : p 25 < p 28 := g.first 28 25 22 19 (by decide) h9 h5
  have h11 : p (-14) < p 17 := lt_trans h1 (edge208 g)
  have h12 : p 28 < p 17 := lt_trans (edge193 g) h11
  have h13 : p 28 < p 39 := g.middle 50 39 28 17 (by decide) (edge185 g) h12
  have h14 : p 28 < p 26 := lt_trans h13 (edge117 g)
  have h15 : p (-14) < p 14 := lt_trans h1 (edge186 g)
  have h16 : p 26 < p 14 := lt_trans (edge121 g) h15
  have h17 : p 26 < p 38 := g.middle 50 38 26 14 (by decide) (edge190 g) h16
  have h18 : p 26 < p 25 := lt_trans h17 (edge75 g)
  have h19 : p 28 < p 25 := lt_trans h14 h18
  exact lt_asymm h10 h19

private theorem edge210 (g : Grid p) : p (-40) < p (-26) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-26) < p (-12) := g.middle 2 (-12) (-26) (-40) (by decide) (g.cut 2 (-12) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-12) (-26) (by decide))

private theorem edge211 (g : Grid p) : p (-40) < p 18 :=
  lt_trans (edge210 g) (edge183 g)

private theorem edge212 (g : Grid p) : p (-40) < p 19 :=
  lt_trans (edge210 g) (edge144 g)

private theorem edge213 (g : Grid p) : p (-40) < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p 19 := lt_trans assumed (edge212 g)
  have h2 : p 24 < p 19 := lt_trans (edge41 g) h1
  have h3 : p 14 < p 19 := g.last 29 24 19 14 (by decide) (edge204 g) h2
  have h4 : p 22 < p 19 := lt_trans (edge60 g) h3
  have h5 : p (-22) < p 18 := lt_trans assumed (edge211 g)
  have h6 : p 25 < p 18 := lt_trans (edge23 g) h5
  have h7 : p 25 < p 32 := g.middle 39 32 25 18 (by decide) (edge177 g) h6
  have h8 : p 25 < p 22 := lt_trans h7 (edge50 g)
  have h9 : p 25 < p 28 := g.first 28 25 22 19 (by decide) h8 h4
  have h10 : p 38 < p 28 := lt_trans (edge75 g) h9
  have h11 : p 38 < p 48 := g.first 48 38 28 18 (by decide) h10 (edge66 g)
  have h12 : p (-22) < p (-26) := lt_trans assumed (edge210 g)
  have h13 : p (-32) < p (-26) := lt_trans (edge2 g) h12
  have h14 : p (-20) < p (-26) := g.middle (-32) (-26) (-20) (-14) (by decide) h13 (edge79 g)
  have h15 : p (-20) < p 14 := lt_trans h14 (edge98 g)
  have h16 : p 26 < p 14 := lt_trans (edge78 g) h15
  have h17 : p 26 < p 38 := g.middle 50 38 26 14 (by decide) (edge190 g) h16
  have h18 : p 48 < p 38 := lt_trans (edge73 g) h17
  exact lt_asymm h11 h18

private theorem edge214 (g : Grid p) : p (-27) < p (-22) :=
  lt_trans (edge209 g) (edge213 g)

private theorem edge215 (g : Grid p) : p (-54) < p (-31) :=
  g.middle (-8) (-31) (-54) (-77) (by decide) (g.cut (-8) (-31) (by decide)) (g.cut (-54) (-77) (by decide))

private theorem edge216 (g : Grid p) : p (-30) < p (-22) :=
  lt_trans (edge105 g) (edge213 g)

private theorem edge217 (g : Grid p) : p (-30) < p (-38) :=
  g.first (-38) (-30) (-22) (-14) (by decide) (edge216 g) (edge3 g)

private theorem edge218 (g : Grid p) : p (-51) < p (-38) :=
  lt_trans (edge89 g) (edge217 g)

private theorem edge219 (g : Grid p) : p (-51) < p (-64) :=
  g.first (-64) (-51) (-38) (-25) (by decide) (edge218 g) (edge0 g)

private theorem edge220 (g : Grid p) : p (-64) < p (-33) :=
  g.middle (-2) (-33) (-64) (-95) (by decide) (g.cut (-2) (-33) (by decide)) (g.cut (-64) (-95) (by decide))

private theorem edge221 (g : Grid p) : p (-51) < p (-33) :=
  lt_trans (edge219 g) (edge220 g)

private theorem edge222 (g : Grid p) : p (-33) < p (-22) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-22) < p (-11) := g.middle 0 (-11) (-22) (-33) (by decide) (g.cut 0 (-11) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-11) (-22) (by decide))

private theorem edge223 (g : Grid p) : p (-33) < p (-15) :=
  lt_trans (edge222 g) (edge18 g)

private theorem edge224 (g : Grid p) : p (-51) < p (-69) :=
  g.first (-69) (-51) (-33) (-15) (by decide) (edge221 g) (edge223 g)

private theorem edge225 (g : Grid p) : p (-69) < p (-41) :=
  g.middle (-13) (-41) (-69) (-97) (by decide) (g.cut (-13) (-41) (by decide)) (g.cut (-69) (-97) (by decide))

private theorem edge226 (g : Grid p) : p (-51) < p (-41) :=
  lt_trans (edge224 g) (edge225 g)

private theorem edge227 (g : Grid p) : p (-31) < p (-21) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-21) < p (-11) := g.middle (-1) (-11) (-21) (-31) (by decide) (g.cut (-1) (-11) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-11) (-21) (by decide))

private theorem edge228 (g : Grid p) : p (-31) < p (-41) :=
  g.middle (-51) (-41) (-31) (-21) (by decide) (edge226 g) (edge227 g)

private theorem edge229 (g : Grid p) : p (-54) < p (-41) :=
  lt_trans (edge215 g) (edge228 g)

private theorem edge230 (g : Grid p) : p (-39) < p (-15) :=
  lt_trans (edge172 g) (edge18 g)

private theorem edge231 (g : Grid p) : p (-28) < p (-15) :=
  lt_trans (edge151 g) (edge230 g)

private theorem edge232 (g : Grid p) : p (-28) < p (-41) :=
  g.middle (-54) (-41) (-28) (-15) (by decide) (edge229 g) (edge231 g)

private theorem edge233 (g : Grid p) : p (-27) < p (-26) :=
  lt_trans (edge209 g) (edge210 g)

private theorem edge234 (g : Grid p) : p (-50) < p (-28) :=
  g.middle (-6) (-28) (-50) (-72) (by decide) (g.cut (-6) (-28) (by decide)) (g.cut (-50) (-72) (by decide))

private theorem edge235 (g : Grid p) : p (-50) < p (-41) :=
  lt_trans (edge234 g) (edge232 g)

private theorem edge236 (g : Grid p) : p (-40) < p (-15) :=
  lt_trans (edge213 g) (edge18 g)

private theorem edge237 (g : Grid p) : p (-27) < p (-15) :=
  lt_trans (edge209 g) (edge236 g)

private theorem edge238 (g : Grid p) : p (-27) < p (-39) :=
  g.middle (-51) (-39) (-27) (-15) (by decide) (edge125 g) (edge237 g)

private theorem edge239 (g : Grid p) : p (-64) < p (-38) :=
  g.middle (-12) (-38) (-64) (-90) (by decide) (g.cut (-12) (-38) (by decide)) (g.cut (-64) (-90) (by decide))

private theorem edge240 (g : Grid p) : p (-38) < p (-16) :=
  lt_trans (edge0 g) (edge196 g)

private theorem edge241 (g : Grid p) : p (-36) < p (-16) :=
  lt_trans (edge175 g) (edge7 g)

private theorem edge242 (g : Grid p) : p (-50) < p (-36) :=
  lt_trans (edge6 g) (edge174 g)

private theorem edge243 (g : Grid p) : p 69 < p 22 :=
  g.middle (-25) 22 69 116 (by decide) (edge46 g) (g.cut 69 116 (by decide))

private theorem edge244 (g : Grid p) : p 69 < p 15 :=
  lt_trans (edge243 g) (edge43 g)

private theorem edge245 (g : Grid p) : p (-39) < p 15 :=
  g.middle 69 15 (-39) (-93) (by decide) (edge244 g) (g.cut (-39) (-93) (by decide))

private theorem edge246 (g : Grid p) : p 67 < p 21 :=
  g.middle (-25) 21 67 113 (by decide) (edge15 g) (g.cut 67 113 (by decide))

private theorem edge247 (g : Grid p) : p 67 < p 14 :=
  lt_trans (edge246 g) (edge33 g)

private theorem edge248 (g : Grid p) : p (-39) < p 14 :=
  g.middle 67 14 (-39) (-92) (by decide) (edge247 g) (g.cut (-39) (-92) (by decide))

private theorem edge249 (g : Grid p) : p 51 < p 29 :=
  g.middle 7 29 51 73 (by decide) (g.cut 7 29 (by decide)) (g.cut 51 73 (by decide))

private theorem edge250 (g : Grid p) : p (-39) < p (-20) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-20) < p 19 := lt_trans assumed (edge154 g)
  have h2 : p 25 < p 19 := lt_trans (edge62 g) h1
  have h3 : p (-20) < p 20 := lt_trans assumed (edge166 g)
  have h4 : p 26 < p 20 := lt_trans (edge78 g) h3
  have h5 : p 26 < p 32 := g.first 32 26 20 14 (by decide) h4 (edge10 g)
  have h6 : p 50 < p 32 := lt_trans (edge86 g) h5
  have h7 : p 50 < p 68 := g.first 68 50 32 14 (by decide) h6 (edge34 g)
  have h8 : p 50 < p 38 := lt_trans h7 (edge76 g)
  have h9 : p (-20) < p 14 := lt_trans assumed (edge248 g)
  have h10 : p 26 < p 14 := lt_trans (edge78 g) h9
  have h11 : p 26 < p 38 := g.middle 50 38 26 14 (by decide) h8 h10
  have h12 : p 48 < p 38 := lt_trans (edge73 g) h11
  have h13 : p 28 < p 38 := g.middle 48 38 28 18 (by decide) h12 (edge66 g)
  have h14 : p 28 < p 25 := lt_trans h13 (edge75 g)
  have h15 : p (-20) < p (-22) := lt_trans assumed (edge172 g)
  have h16 : p (-30) < p (-22) := lt_trans (edge95 g) h15
  have h17 : p (-30) < p (-38) := g.first (-38) (-30) (-22) (-14) (by decide) h16 (edge3 g)
  have h18 : p (-30) < p (-25) := lt_trans h17 (edge0 g)
  have h19 : p (-20) < p (-15) := lt_trans assumed (edge230 g)
  have h20 : p (-20) < p (-25) := g.middle (-30) (-25) (-20) (-15) (by decide) h18 h19
  have h21 : p (-20) < p 22 := lt_trans h20 (edge46 g)
  have h22 : p 25 < p 22 := lt_trans (edge62 g) h21
  have h23 : p 19 < p 22 := g.last 28 25 22 19 (by decide) h14 h22
  have h24 : p 19 < p 14 := lt_trans h23 (edge60 g)
  have h25 : p 29 < p 22 := lt_trans (edge133 g) h21
  have h26 : p 29 < p 36 := g.first 36 29 22 15 (by decide) h25 (edge43 g)
  have h27 : p 29 < p 24 := lt_trans h26 (edge29 g)
  have h28 : p 19 < p 24 := g.middle 29 24 19 14 (by decide) h27 h24
  have h29 : p 25 < p 24 := lt_trans h2 h28
  have h30 : p 26 < p 25 := lt_trans h11 (edge75 g)
  have h31 : p 26 < p 27 := g.first 27 26 25 24 (by decide) h30 h29
  have h32 : p 49 < p 32 := lt_trans (edge57 g) h5
  have h33 : p 49 < p 66 := g.first 66 49 32 15 (by decide) h32 (edge69 g)
  have h34 : p 49 < p 39 := lt_trans h33 (edge56 g)
  have h35 : p 29 < p 39 := g.middle 49 39 29 19 (by decide) h34 (edge72 g)
  have h36 : p 51 < p 39 := lt_trans (edge249 g) h35
  have h37 : p (-20) < p 15 := lt_trans assumed (edge245 g)
  have h38 : p 27 < p 15 := lt_trans (edge171 g) h37
  have h39 : p 27 < p 39 := g.middle 51 39 27 15 (by decide) h36 h38
  have h40 : p 26 < p 39 := lt_trans h31 h39
  have h41 : p 26 < p 13 := g.middle 0 13 26 39 (by decide) (g.cut 0 13 (by decide)) h40
  exact lt_asymm h41 (g.cut 13 26 (by decide))

private theorem edge251 (g : Grid p) : p (-39) < p (-16) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-16) < p (-22) := lt_trans assumed (edge172 g)
  have h2 : p (-36) < p (-22) := lt_trans (edge241 g) h1
  have h3 : p (-50) < p (-64) := g.first (-64) (-50) (-36) (-22) (by decide) (edge242 g) h2
  have h4 : p (-50) < p (-38) := lt_trans h3 (edge239 g)
  have h5 : p (-16) < p (-26) := lt_trans assumed (edge100 g)
  have h6 : p (-38) < p (-26) := lt_trans (edge240 g) h5
  have h7 : p (-14) < p (-26) := g.last (-50) (-38) (-26) (-14) (by decide) h4 h6
  have h8 : p (-14) < p (-18) := lt_trans h7 (edge101 g)
  have h9 : p (-20) < p (-18) := lt_trans (edge79 g) h8
  have h10 : p (-24) < p (-22) := lt_trans (edge7 g) h1
  have h11 : p (-20) < p (-22) := g.middle (-24) (-22) (-20) (-18) (by decide) h10 h9
  have h12 : p (-20) < p (-15) := lt_trans h11 (edge18 g)
  have h13 : p (-16) < p (-20) := lt_trans assumed (edge250 g)
  have h14 : p (-25) < p (-20) := lt_trans (edge196 g) h13
  have h15 : p (-25) < p (-30) := g.first (-30) (-25) (-20) (-15) (by decide) h14 h12
  have h16 : p (-38) < p (-30) := lt_trans (edge0 g) h15
  have h17 : p (-30) < p (-22) := lt_trans (edge95 g) h11
  have h18 : p (-30) < p (-38) := g.first (-38) (-30) (-22) (-14) (by decide) h17 (edge3 g)
  exact lt_asymm h16 h18

private theorem edge252 (g : Grid p) : p (-27) < p (-16) :=
  lt_trans (edge238 g) (edge251 g)

private theorem edge253 (g : Grid p) : p (-34) < p (-23) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-23) < p (-12) := g.middle (-1) (-12) (-23) (-34) (by decide) (g.cut (-1) (-12) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-12) (-23) (by decide))

private theorem edge254 (g : Grid p) : p (-49) < p (-41) :=
  lt_trans (edge63 g) (edge232 g)

private theorem edge255 (g : Grid p) : p (-66) < p (-38) :=
  g.middle (-10) (-38) (-66) (-94) (by decide) (g.cut (-10) (-38) (by decide)) (g.cut (-66) (-94) (by decide))

private theorem edge256 (g : Grid p) : p (-32) < p (-21) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-21) < p (-10) := g.middle 1 (-10) (-21) (-32) (by decide) (g.cut 1 (-10) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-10) (-21) (by decide))

private theorem edge257 (g : Grid p) : p (-54) < p (-30) :=
  g.middle (-6) (-30) (-54) (-78) (by decide) (g.cut (-6) (-30) (by decide)) (g.cut (-54) (-78) (by decide))

private theorem edge258 (g : Grid p) : p (-54) < p (-40) :=
  lt_trans (edge257 g) (edge105 g)

private theorem edge259 (g : Grid p) : p (-54) < p (-68) :=
  g.first (-68) (-54) (-40) (-26) (by decide) (edge258 g) (edge210 g)

private theorem edge260 (g : Grid p) : p (-54) < p (-34) :=
  lt_trans (edge259 g) (edge40 g)

private theorem edge261 (g : Grid p) : p (-32) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-28) < p (-32) := lt_trans (edge232 g) assumed
  have h2 : p (-49) < p (-32) := lt_trans (edge254 g) assumed
  have h3 : p (-49) < p (-66) := g.first (-66) (-49) (-32) (-15) (by decide) h2 (edge19 g)
  have h4 : p (-49) < p (-38) := lt_trans h3 (edge255 g)
  have h5 : p (-27) < p (-38) := g.middle (-49) (-38) (-27) (-16) (by decide) h4 (edge252 g)
  have h6 : p (-27) < p (-25) := lt_trans h5 (edge0 g)
  have h7 : p (-23) < p (-32) := g.last (-50) (-41) (-32) (-23) (by decide) (edge235 g) assumed
  have h8 : p (-23) < p (-21) := lt_trans h7 (edge256 g)
  have h9 : p (-23) < p (-25) := g.middle (-27) (-25) (-23) (-21) (by decide) h6 h8
  have h10 : p (-34) < p (-25) := lt_trans (edge253 g) h9
  have h11 : p (-34) < p (-43) := g.first (-43) (-34) (-25) (-16) (by decide) h10 (edge196 g)
  have h12 : p (-54) < p (-43) := lt_trans (edge260 g) h11
  have h13 : p (-32) < p (-43) := g.middle (-54) (-43) (-32) (-21) (by decide) h12 (edge256 g)
  have h14 : p (-28) < p (-43) := lt_trans h1 h13
  have h15 : p (-28) < p (-13) := g.middle 2 (-13) (-28) (-43) (by decide) (g.cut 2 (-13) (by decide)) h14
  exact lt_asymm h15 (g.cut (-13) (-28) (by decide))

private theorem edge262 (g : Grid p) : p (-50) < p (-38) :=
  lt_trans (edge74 g) (edge217 g)

private theorem edge263 (g : Grid p) : p (-27) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-28) < p (-27) := lt_trans (edge232 g) assumed
  have h2 : p (-25) < p (-26) := g.last (-28) (-27) (-26) (-25) (by decide) h1 (edge233 g)
  have h3 : p (-38) < p (-26) := lt_trans (edge0 g) h2
  have h4 : p (-14) < p (-26) := g.last (-50) (-38) (-26) (-14) (by decide) (edge262 g) h3
  have h5 : p (-32) < p (-27) := lt_trans (edge261 g) assumed
  have h6 : p (-17) < p (-22) := g.last (-32) (-27) (-22) (-17) (by decide) h5 (edge214 g)
  have h7 : p (-17) < p (-14) := lt_trans h6 (edge3 g)
  have h8 : p (-26) < p (-14) := lt_trans (edge65 g) h7
  exact lt_asymm h4 h8

private theorem impossible (g : Grid p) : False := by
  have h1 : p (-27) < p (-13) := g.middle 1 (-13) (-27) (-41) (by decide) (g.cut 1 (-13) (by decide)) (edge263 g)
  exact lt_asymm h1 (g.cut (-13) (-27) (by decide))

end CutGrid

/-- Three separation thresholds on the integer grid already force a 4-AP. -/
theorem three_band_grid (p : ℤ → ℕ) (inj : Function.Injective p) (free : FourFree p)
    (cuts : ∀ x y, bandIndex x < bandIndex y → p x < p y) : False :=
  CutGrid.impossible ⟨inj,free,cuts⟩

end Erdos195
