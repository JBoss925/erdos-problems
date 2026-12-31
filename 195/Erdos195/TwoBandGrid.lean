module

public import Erdos195.BandJoint

@[expose] public section
namespace Erdos195

/- A finite certificate on two radial cuts. Each comparison follows from
a cut, transitivity, or exclusion of an increasing four-term progression.
A trial assumes the reverse comparison and ends with a two-cycle. -/
namespace PairGrid

/-- Only comparisons between the core and the middle band, and between
the middle and outer bands, are tested. -/
def Separated (x y : ℤ) : Prop :=
  (|x| ≤ 6 ∧ 7 ≤ |y| ∧ |y| ≤ 30) ∨
  (7 ≤ |x| ∧ |x| ≤ 30 ∧ 31 ≤ |y| ∧ |y| ≤ 66)

instance (x y : ℤ) : Decidable (Separated x y) := by
  unfold Separated
  infer_instance

private structure Grid (p : ℤ → ℕ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  cut : ∀ x y, PairGrid.Separated x y → p x < p y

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

private theorem edge0 (g : Grid p) : p (-50) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-35) < p (-20) := g.middle (-5) (-20) (-35) (-50) (by decide) (g.cut (-5) (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-35) (by decide))

private theorem edge1 (g : Grid p) : p (-96) < p (-63) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-63) < p (-30) := g.middle 3 (-30) (-63) (-96) (by decide) (g.cut 3 (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-63) (by decide))

private theorem edge2 (g : Grid p) : p (-65) < p (-45) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-45) < p (-25) := g.middle (-5) (-25) (-45) (-65) (by decide) (g.cut (-5) (-25) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-25) (-45) (by decide))

private theorem edge3 (g : Grid p) : p (-48) < p (-32) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-32) < p (-16) := g.middle 0 (-16) (-32) (-48) (by decide) (g.cut 0 (-16) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-16) (-32) (by decide))

private theorem edge4 (g : Grid p) : p (-66) < p (-44) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-44) < p (-22) := g.middle 0 (-22) (-44) (-66) (by decide) (g.cut 0 (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-44) (by decide))

private theorem edge5 (g : Grid p) : p (-74) < p (-48) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-48) < p (-22) := g.middle 4 (-22) (-48) (-74) (by decide) (g.cut 4 (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-48) (by decide))

private theorem edge6 (g : Grid p) : p (-62) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-40) < p (-18) := g.middle 4 (-18) (-40) (-62) (by decide) (g.cut 4 (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-40) (by decide))

private theorem edge7 (g : Grid p) : p (-78) < p (-52) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-26) := g.middle 0 (-26) (-52) (-78) (by decide) (g.cut 0 (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-52) (by decide))

private theorem edge8 (g : Grid p) : p (-56) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-22) := g.middle (-5) (-22) (-39) (-56) (by decide) (g.cut (-5) (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-39) (by decide))

private theorem edge9 (g : Grid p) : p (-55) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-21) := g.middle (-4) (-21) (-38) (-55) (by decide) (g.cut (-4) (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-38) (by decide))

private theorem edge10 (g : Grid p) : p (-64) < p (-44) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-44) < p (-24) := g.middle (-4) (-24) (-44) (-64) (by decide) (g.cut (-4) (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-44) (by decide))

private theorem edge11 (g : Grid p) : p (-73) < p (-47) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-47) < p (-21) := g.middle 5 (-21) (-47) (-73) (by decide) (g.cut 5 (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-47) (by decide))

private theorem edge12 (g : Grid p) : p (-82) < p (-56) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-56) < p (-30) := g.middle (-4) (-30) (-56) (-82) (by decide) (g.cut (-4) (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-56) (by decide))

private theorem edge13 (g : Grid p) : p (-45) < p (-31) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-31) < p (-17) := g.middle (-3) (-17) (-31) (-45) (by decide) (g.cut (-3) (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-31) (by decide))

private theorem edge14 (g : Grid p) : p (-90) < p (-60) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-60) < p (-30) := g.middle 0 (-30) (-60) (-90) (by decide) (g.cut 0 (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-60) (by decide))

private theorem edge15 (g : Grid p) : p (-53) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-34) < p (-15) := g.middle 4 (-15) (-34) (-53) (by decide) (g.cut 4 (-15) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-15) (-34) (by decide))

private theorem edge16 (g : Grid p) : p (-66) < p (-46) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-46) < p (-26) := g.middle (-6) (-26) (-46) (-66) (by decide) (g.cut (-6) (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-46) (by decide))

private theorem edge17 (g : Grid p) : p (-50) < p (-32) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-32) < p (-14) := g.middle 4 (-14) (-32) (-50) (by decide) (g.cut 4 (-14) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-14) (-32) (by decide))

private theorem edge18 (g : Grid p) : p (-74) < p (-51) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-51) < p (-28) := g.middle (-5) (-28) (-51) (-74) (by decide) (g.cut (-5) (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-51) (by decide))

private theorem edge19 (g : Grid p) : p (-76) < p (-52) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-28) := g.middle (-4) (-28) (-52) (-76) (by decide) (g.cut (-4) (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-52) (by decide))

private theorem edge20 (g : Grid p) : p (-52) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-36) < p (-20) := g.middle (-4) (-20) (-36) (-52) (by decide) (g.cut (-4) (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-36) (by decide))

private theorem edge21 (g : Grid p) : p (-76) < p (-36) :=
  lt_trans (edge19 g) (edge20 g)

private theorem edge22 (g : Grid p) : p (-60) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-40) < p (-20) := g.middle 0 (-20) (-40) (-60) (by decide) (g.cut 0 (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-40) (by decide))

private theorem edge23 (g : Grid p) : p (-61) < p (-42) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-42) < p (-23) := g.middle (-4) (-23) (-42) (-61) (by decide) (g.cut (-4) (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-42) (by decide))

private theorem edge24 (g : Grid p) : p (-86) < p (-56) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-56) < p (-26) := g.middle 4 (-26) (-56) (-86) (by decide) (g.cut 4 (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-56) (by decide))

private theorem edge25 (g : Grid p) : p (-58) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-40) < p (-22) := g.middle (-4) (-22) (-40) (-58) (by decide) (g.cut (-4) (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-40) (by decide))

private theorem edge26 (g : Grid p) : p (-67) < p (-45) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-45) < p (-23) := g.middle (-1) (-23) (-45) (-67) (by decide) (g.cut (-1) (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-45) (by decide))

private theorem edge27 (g : Grid p) : p (-49) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-34) < p (-19) := g.middle (-4) (-19) (-34) (-49) (by decide) (g.cut (-4) (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-34) (by decide))

private theorem edge28 (g : Grid p) : p (-59) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-41) < p (-23) := g.middle (-5) (-23) (-41) (-59) (by decide) (g.cut (-5) (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-41) (by decide))

private theorem edge29 (g : Grid p) : p (-49) < p (-31) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-31) < p (-13) := g.middle 5 (-13) (-31) (-49) (by decide) (g.cut 5 (-13) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-13) (-31) (by decide))

private theorem edge30 (g : Grid p) : p (-80) < p (-55) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-55) < p (-30) := g.middle (-5) (-30) (-55) (-80) (by decide) (g.cut (-5) (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-55) (by decide))

private theorem edge31 (g : Grid p) : p (-73) < p (-50) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-27) := g.middle (-4) (-27) (-50) (-73) (by decide) (g.cut (-4) (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-50) (by decide))

private theorem edge32 (g : Grid p) : p (-56) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-37) < p (-18) := g.middle 1 (-18) (-37) (-56) (by decide) (g.cut 1 (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-37) (by decide))

private theorem edge33 (g : Grid p) : p (-64) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-41) < p (-18) := g.middle 5 (-18) (-41) (-64) (by decide) (g.cut 5 (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-41) (by decide))

private theorem edge34 (g : Grid p) : p (-75) < p (-52) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-29) := g.middle (-6) (-29) (-52) (-75) (by decide) (g.cut (-6) (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-52) (by decide))

private theorem edge35 (g : Grid p) : p 27 < p 16 :=
  g.middle 5 16 27 38 (by decide) (g.cut 5 16 (by decide)) (g.cut 27 38 (by decide))

private theorem edge36 (g : Grid p) : p (-19) < p (-7) :=
  g.middle 5 (-7) (-19) (-31) (by decide) (g.cut 5 (-7) (by decide)) (g.cut (-19) (-31) (by decide))

private theorem edge37 (g : Grid p) : p (-75) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-7) < p 27 := g.first 27 (-7) (-41) (-75) (by decide) (g.cut (-7) (-41) (by decide)) assumed
  have h2 : p (-7) < p 16 := lt_trans h1 (edge35 g)
  have h3 : p (-7) < p (-30) := g.first (-30) (-7) 16 39 (by decide) h2 (g.cut 16 39 (by decide))
  have h4 : p (-41) < p (-52) := lt_trans assumed (edge34 g)
  have h5 : p (-30) < p (-19) := g.first (-19) (-30) (-41) (-52) (by decide) (g.cut (-30) (-41) (by decide)) h4
  have h6 : p (-30) < p (-7) := lt_trans h5 (edge36 g)
  exact lt_asymm h3 h6

private theorem edge38 (g : Grid p) : p (-94) < p (-61) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-61) < p (-28) := g.middle 5 (-28) (-61) (-94) (by decide) (g.cut 5 (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-61) (by decide))

private theorem edge39 (g : Grid p) : p (-48) < p (-33) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-33) < p (-18) := g.middle (-3) (-18) (-33) (-48) (by decide) (g.cut (-3) (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-33) (by decide))

private theorem edge40 (g : Grid p) : p (-67) < p (-43) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-43) < p (-19) := g.middle 5 (-19) (-43) (-67) (by decide) (g.cut 5 (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-43) (by decide))

private theorem edge41 (g : Grid p) : p (-91) < p (-59) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-59) < p (-27) := g.middle 5 (-27) (-59) (-91) (by decide) (g.cut 5 (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-59) (by decide))

private theorem edge42 (g : Grid p) : p (-49) < p (-32) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-32) < p (-15) := g.middle 2 (-15) (-32) (-49) (by decide) (g.cut 2 (-15) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-15) (-32) (by decide))

private theorem edge43 (g : Grid p) : p (-92) < p (-61) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-61) < p (-30) := g.middle 1 (-30) (-61) (-92) (by decide) (g.cut 1 (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-61) (by decide))

private theorem edge44 (g : Grid p) : p (-83) < p (-55) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-55) < p (-27) := g.middle 1 (-27) (-55) (-83) (by decide) (g.cut 1 (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-55) (by decide))

private theorem edge45 (g : Grid p) : p (-99) < p (-64) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-64) < p (-29) := g.middle 6 (-29) (-64) (-99) (by decide) (g.cut 6 (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-64) (by decide))

private theorem edge46 (g : Grid p) : p (-73) < p (-48) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-48) < p (-23) := g.middle 2 (-23) (-48) (-73) (by decide) (g.cut 2 (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-48) (by decide))

private theorem edge47 (g : Grid p) : p (-45) < p (-32) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-32) < p (-19) := g.middle (-6) (-19) (-32) (-45) (by decide) (g.cut (-6) (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-32) (by decide))

private theorem edge48 (g : Grid p) : p (-50) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-34) < p (-18) := g.middle (-2) (-18) (-34) (-50) (by decide) (g.cut (-2) (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-34) (by decide))

private theorem edge49 (g : Grid p) : p (-85) < p (-56) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-56) < p (-27) := g.middle 2 (-27) (-56) (-85) (by decide) (g.cut 2 (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-56) (by decide))

private theorem edge50 (g : Grid p) : p (-66) < p (-43) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-43) < p (-20) := g.middle 3 (-20) (-43) (-66) (by decide) (g.cut 3 (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-43) (by decide))

private theorem edge51 (g : Grid p) : p (-54) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-35) < p (-16) := g.middle 3 (-16) (-35) (-54) (by decide) (g.cut 3 (-16) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-16) (-35) (by decide))

private theorem edge52 (g : Grid p) : p (-63) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-41) < p (-19) := g.middle 3 (-19) (-41) (-63) (by decide) (g.cut 3 (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-41) (by decide))

private theorem edge53 (g : Grid p) : p (-60) < p (-42) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-42) < p (-24) := g.middle (-6) (-24) (-42) (-60) (by decide) (g.cut (-6) (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-42) (by decide))

private theorem edge54 (g : Grid p) : p (-78) < p (-54) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-54) < p (-30) := g.middle (-6) (-30) (-54) (-78) (by decide) (g.cut (-6) (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-54) (by decide))

private theorem edge55 (g : Grid p) : p (-47) < p (-33) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-33) < p (-19) := g.middle (-5) (-19) (-33) (-47) (by decide) (g.cut (-5) (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-33) (by decide))

private theorem edge56 (g : Grid p) : p (-55) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-37) < p (-19) := g.middle (-1) (-19) (-37) (-55) (by decide) (g.cut (-1) (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-37) (by decide))

private theorem edge57 (g : Grid p) : p (-73) < p (-49) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-25) := g.middle (-1) (-25) (-49) (-73) (by decide) (g.cut (-1) (-25) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-25) (-49) (by decide))

private theorem edge58 (g : Grid p) : p (-45) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-59) < p (-45) := lt_trans (edge28 g) assumed
  have h2 : p (-59) < p (-73) := g.first (-73) (-59) (-45) (-31) (by decide) h1 (edge13 g)
  have h3 : p (-91) < p (-73) := lt_trans (edge41 g) h2
  have h4 : p (-55) < p (-73) := g.middle (-91) (-73) (-55) (-37) (by decide) h3 (edge56 g)
  have h5 : p (-55) < p (-48) := lt_trans h4 (edge46 g)
  have h6 : p (-59) < p (-50) := lt_trans h2 (edge31 g)
  have h7 : p (-41) < p (-32) := lt_trans assumed (edge47 g)
  have h8 : p (-41) < p (-50) := g.middle (-59) (-50) (-41) (-32) (by decide) h6 h7
  have h9 : p (-41) < p (-34) := lt_trans h8 (edge48 g)
  have h10 : p (-41) < p (-48) := g.middle (-55) (-48) (-41) (-34) (by decide) h5 h9
  have h11 : p (-64) < p (-48) := lt_trans (edge33 g) h10
  have h12 : p (-64) < p (-80) := g.first (-80) (-64) (-48) (-32) (by decide) h11 (edge3 g)
  have h13 : p (-99) < p (-80) := lt_trans (edge45 g) h12
  have h14 : p (-61) < p (-80) := g.middle (-99) (-80) (-61) (-42) (by decide) h13 (edge23 g)
  have h15 : p (-55) < p (-47) := lt_trans h4 (edge11 g)
  have h16 : p (-80) < p (-47) := lt_trans (edge30 g) h15
  have h17 : p (-61) < p (-47) := lt_trans h14 h16
  have h18 : p (-61) < p (-75) := g.first (-75) (-61) (-47) (-33) (by decide) h17 (edge55 g)
  have h19 : p (-94) < p (-75) := lt_trans (edge38 g) h18
  have h20 : p (-56) < p (-75) := g.middle (-94) (-75) (-56) (-37) (by decide) h19 (edge32 g)
  have h21 : p (-75) < p (-45) := lt_trans (edge37 g) assumed
  have h22 : p (-56) < p (-45) := lt_trans h20 h21
  have h23 : p (-61) < p (-55) := lt_trans h14 (edge30 g)
  have h24 : p (-55) < p (-49) := lt_trans h4 (edge57 g)
  have h25 : p (-43) < p (-49) := g.last (-61) (-55) (-49) (-43) (by decide) h23 h24
  have h26 : p (-67) < p (-49) := lt_trans (edge40 g) h25
  have h27 : p (-67) < p (-85) := g.first (-85) (-67) (-49) (-31) (by decide) h26 (edge29 g)
  have h28 : p (-67) < p (-56) := lt_trans h27 (edge49 g)
  have h29 : p (-34) < p (-45) := g.last (-67) (-56) (-45) (-34) (by decide) h28 h22
  have h30 : p (-50) < p (-45) := lt_trans (edge48 g) h29
  have h31 : p (-80) < p (-73) := lt_trans (edge30 g) h4
  have h32 : p (-61) < p (-73) := lt_trans h14 h31
  have h33 : p (-92) < p (-73) := lt_trans (edge43 g) h32
  have h34 : p (-54) < p (-73) := g.middle (-92) (-73) (-54) (-35) (by decide) h33 (edge51 g)
  have h35 : p (-54) < p (-48) := lt_trans h34 (edge46 g)
  have h36 : p (-63) < p (-48) := lt_trans (edge52 g) h10
  have h37 : p (-63) < p (-78) := g.first (-78) (-63) (-48) (-33) (by decide) h36 (edge39 g)
  have h38 : p (-96) < p (-78) := lt_trans (edge1 g) h37
  have h39 : p (-60) < p (-78) := g.middle (-96) (-78) (-60) (-42) (by decide) h38 (edge53 g)
  have h40 : p (-60) < p (-54) := lt_trans h39 (edge54 g)
  have h41 : p (-60) < p (-66) := g.first (-66) (-60) (-54) (-48) (by decide) h40 h35
  have h42 : p (-66) < p (-49) := lt_trans (edge50 g) h25
  have h43 : p (-66) < p (-83) := g.first (-83) (-66) (-49) (-32) (by decide) h42 (edge42 g)
  have h44 : p (-66) < p (-55) := lt_trans h43 (edge44 g)
  have h45 : p (-60) < p (-55) := lt_trans h41 h44
  have h46 : p (-55) < p (-50) := lt_trans h4 (edge31 g)
  have h47 : p (-45) < p (-50) := g.last (-60) (-55) (-50) (-45) (by decide) h45 h46
  exact lt_asymm h30 h47

private theorem edge59 (g : Grid p) : p (-53) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-35) < p (-17) := g.middle 1 (-17) (-35) (-53) (by decide) (g.cut 1 (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-35) (by decide))

private theorem edge60 (g : Grid p) : p (-71) < p (-49) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-27) := g.middle (-5) (-27) (-49) (-71) (by decide) (g.cut (-5) (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-49) (by decide))

private theorem edge61 (g : Grid p) : p (-89) < p (-58) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-58) < p (-27) := g.middle 4 (-27) (-58) (-89) (by decide) (g.cut 4 (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-58) (by decide))

private theorem edge62 (g : Grid p) : p (-59) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-40) < p (-21) := g.middle (-2) (-21) (-40) (-59) (by decide) (g.cut (-2) (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-40) (by decide))

private theorem edge63 (g : Grid p) : p (-90) < p (-59) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-59) < p (-28) := g.middle 3 (-28) (-59) (-90) (by decide) (g.cut 3 (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-59) (by decide))

private theorem edge64 (g : Grid p) : p 26 < p 16 :=
  g.middle 6 16 26 36 (by decide) (g.cut 6 16 (by decide)) (g.cut 26 36 (by decide))

private theorem edge65 (g : Grid p) : p (-20) < p (-7) :=
  g.middle 6 (-7) (-20) (-33) (by decide) (g.cut 6 (-7) (by decide)) (g.cut (-20) (-33) (by decide))

private theorem edge66 (g : Grid p) : p (-73) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-7) < p 26 := g.first 26 (-7) (-40) (-73) (by decide) (g.cut (-7) (-40) (by decide)) assumed
  have h2 : p (-7) < p 16 := lt_trans h1 (edge64 g)
  have h3 : p (-7) < p (-30) := g.first (-30) (-7) 16 39 (by decide) h2 (g.cut 16 39 (by decide))
  have h4 : p (-40) < p (-50) := lt_trans assumed (edge31 g)
  have h5 : p (-30) < p (-20) := g.first (-20) (-30) (-40) (-50) (by decide) (g.cut (-30) (-40) (by decide)) h4
  have h6 : p (-30) < p (-7) := lt_trans h5 (edge65 g)
  exact lt_asymm h3 h6

private theorem edge67 (g : Grid p) : p (-45) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-58) < p (-45) := lt_trans (edge25 g) assumed
  have h2 : p (-58) < p (-71) := g.first (-71) (-58) (-45) (-32) (by decide) h1 (edge47 g)
  have h3 : p (-89) < p (-71) := lt_trans (edge61 g) h2
  have h4 : p (-53) < p (-71) := g.middle (-89) (-71) (-53) (-35) (by decide) h3 (edge59 g)
  have h5 : p (-53) < p (-49) := lt_trans h4 (edge60 g)
  have h6 : p (-45) < p (-49) := g.middle (-53) (-49) (-45) (-41) (by decide) h5 (edge58 g)
  have h7 : p (-45) < p (-34) := lt_trans h6 (edge27 g)
  have h8 : p (-59) < p (-45) := lt_trans (edge62 g) assumed
  have h9 : p (-59) < p (-73) := g.first (-73) (-59) (-45) (-31) (by decide) h8 (edge13 g)
  have h10 : p (-90) < p (-73) := lt_trans (edge63 g) h9
  have h11 : p (-56) < p (-73) := g.middle (-90) (-73) (-56) (-39) (by decide) h10 (edge8 g)
  have h12 : p (-73) < p (-45) := lt_trans (edge66 g) assumed
  have h13 : p (-56) < p (-45) := lt_trans h11 h12
  have h14 : p (-56) < p (-67) := g.first (-67) (-56) (-45) (-34) (by decide) h13 h7
  have h15 : p (-85) < p (-67) := lt_trans (edge49 g) h14
  have h16 : p (-67) < p (-49) := lt_trans (edge26 g) h6
  have h17 : p (-67) < p (-85) := g.first (-85) (-67) (-49) (-31) (by decide) h16 (edge29 g)
  exact lt_asymm h15 h17

private theorem edge68 (g : Grid p) : p (-46) < p (-32) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-32) < p (-18) := g.middle (-4) (-18) (-32) (-46) (by decide) (g.cut (-4) (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-32) (by decide))

private theorem edge69 (g : Grid p) : p (-92) < p (-60) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-60) < p (-28) := g.middle 4 (-28) (-60) (-92) (by decide) (g.cut 4 (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-60) (by decide))

private theorem edge70 (g : Grid p) : p (-68) < p (-45) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-45) < p (-22) := g.middle 1 (-22) (-45) (-68) (by decide) (g.cut 1 (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-45) (by decide))

private theorem edge71 (g : Grid p) : p (-66) < p (-45) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-45) < p (-24) := g.middle (-3) (-24) (-45) (-66) (by decide) (g.cut (-3) (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-45) (by decide))

private theorem edge72 (g : Grid p) : p (-54) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-34) < p (-14) := g.middle 6 (-14) (-34) (-54) (by decide) (g.cut 6 (-14) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-14) (-34) (by decide))

private theorem edge73 (g : Grid p) : p (-56) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-20) := g.middle (-2) (-20) (-38) (-56) (by decide) (g.cut (-2) (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-38) (by decide))

private theorem edge74 (g : Grid p) : p (-100) < p (-65) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-65) < p (-30) := g.middle 5 (-30) (-65) (-100) (by decide) (g.cut 5 (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-65) (by decide))

private theorem edge75 (g : Grid p) : p (-81) < p (-52) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-23) := g.middle 6 (-23) (-52) (-81) (by decide) (g.cut 6 (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-52) (by decide))

private theorem edge76 (g : Grid p) : p (-55) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-36) < p (-17) := g.middle 2 (-17) (-36) (-55) (by decide) (g.cut 2 (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-36) (by decide))

private theorem edge77 (g : Grid p) : p (-51) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-36) < p (-21) := g.middle (-6) (-21) (-36) (-51) (by decide) (g.cut (-6) (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-36) (by decide))

private theorem edge78 (g : Grid p) : p (-102) < p (-66) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-66) < p (-30) := g.middle 6 (-30) (-66) (-102) (by decide) (g.cut 6 (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-66) (by decide))

private theorem edge79 (g : Grid p) : p (-74) < p (-50) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-26) := g.middle (-2) (-26) (-50) (-74) (by decide) (g.cut (-2) (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-50) (by decide))

private theorem edge80 (g : Grid p) : p (-57) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-40) < p (-23) := g.middle (-6) (-23) (-40) (-57) (by decide) (g.cut (-6) (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-40) (by decide))

private theorem edge81 (g : Grid p) : p (-93) < p (-60) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-60) < p (-27) := g.middle 6 (-27) (-60) (-93) (by decide) (g.cut 6 (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-60) (by decide))

private theorem edge82 (g : Grid p) : p (-94) < p (-62) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-62) < p (-30) := g.middle 2 (-30) (-62) (-94) (by decide) (g.cut 2 (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-62) (by decide))

private theorem edge83 (g : Grid p) : p (-91) < p (-60) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-60) < p (-29) := g.middle 2 (-29) (-60) (-91) (by decide) (g.cut 2 (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-60) (by decide))

private theorem edge84 (g : Grid p) : p (-62) < p (-42) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-42) < p (-22) := g.middle (-2) (-22) (-42) (-62) (by decide) (g.cut (-2) (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-42) (by decide))

private theorem edge85 (g : Grid p) : p (-80) < p (-54) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-54) < p (-28) := g.middle (-2) (-28) (-54) (-80) (by decide) (g.cut (-2) (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-54) (by decide))

private theorem edge86 (g : Grid p) : p (-86) < p (-58) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-58) < p (-30) := g.middle (-2) (-30) (-58) (-86) (by decide) (g.cut (-2) (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-58) (by decide))

private theorem edge87 (g : Grid p) : p (-82) < p (-55) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-55) < p (-28) := g.middle (-1) (-28) (-55) (-82) (by decide) (g.cut (-1) (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-55) (by decide))

private theorem edge88 (g : Grid p) : p (-59) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-19) := g.middle 1 (-19) (-39) (-59) (by decide) (g.cut 1 (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-39) (by decide))

private theorem edge89 (g : Grid p) : p (-58) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-20) := g.middle (-1) (-20) (-39) (-58) (by decide) (g.cut (-1) (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-39) (by decide))

private theorem edge90 (g : Grid p) : p (-45) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-59) < p (-45) := lt_trans (edge88 g) assumed
  have h2 : p (-59) < p (-73) := g.first (-73) (-59) (-45) (-31) (by decide) h1 (edge13 g)
  have h3 : p (-91) < p (-73) := lt_trans (edge41 g) h2
  have h4 : p (-55) < p (-73) := g.middle (-91) (-73) (-55) (-37) (by decide) h3 (edge56 g)
  have h5 : p (-55) < p (-50) := lt_trans h4 (edge31 g)
  have h6 : p (-45) < p (-50) := g.middle (-55) (-50) (-45) (-40) (by decide) h5 (edge67 g)
  have h7 : p (-45) < p (-34) := lt_trans h6 (edge48 g)
  have h8 : p (-56) < p (-45) := lt_trans (edge8 g) assumed
  have h9 : p (-56) < p (-67) := g.first (-67) (-56) (-45) (-34) (by decide) h8 h7
  have h10 : p (-85) < p (-67) := lt_trans (edge49 g) h9
  have h11 : p (-58) < p (-45) := lt_trans (edge89 g) assumed
  have h12 : p (-58) < p (-71) := g.first (-71) (-58) (-45) (-32) (by decide) h11 (edge47 g)
  have h13 : p (-89) < p (-71) := lt_trans (edge61 g) h12
  have h14 : p (-53) < p (-71) := g.middle (-89) (-71) (-53) (-35) (by decide) h13 (edge59 g)
  have h15 : p (-53) < p (-49) := lt_trans h14 (edge60 g)
  have h16 : p (-45) < p (-49) := g.middle (-53) (-49) (-45) (-41) (by decide) h15 (edge58 g)
  have h17 : p (-67) < p (-49) := lt_trans (edge26 g) h16
  have h18 : p (-67) < p (-85) := g.first (-85) (-67) (-49) (-31) (by decide) h17 (edge29 g)
  exact lt_asymm h10 h18

private theorem edge91 (g : Grid p) : p (-46) < p (-31) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-31) < p (-16) := g.middle (-1) (-16) (-31) (-46) (by decide) (g.cut (-1) (-16) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-16) (-31) (by decide))

private theorem edge92 (g : Grid p) : p (-46) < p (-42) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-60) < p (-46) := lt_trans (edge53 g) assumed
  have h2 : p (-60) < p (-74) := g.first (-74) (-60) (-46) (-32) (by decide) h1 (edge68 g)
  have h3 : p (-93) < p (-74) := lt_trans (edge81 g) h2
  have h4 : p (-55) < p (-74) := g.middle (-93) (-74) (-55) (-36) (by decide) h3 (edge76 g)
  have h5 : p (-55) < p (-50) := lt_trans h4 (edge79 g)
  have h6 : p (-45) < p (-50) := g.middle (-55) (-50) (-45) (-40) (by decide) h5 (edge67 g)
  have h7 : p (-66) < p (-50) := lt_trans (edge71 g) h6
  have h8 : p (-66) < p (-82) := g.first (-82) (-66) (-50) (-34) (by decide) h7 (edge48 g)
  have h9 : p (-102) < p (-82) := lt_trans (edge78 g) h8
  have h10 : p (-62) < p (-82) := g.middle (-102) (-82) (-62) (-42) (by decide) h9 (edge84 g)
  have h11 : p (-82) < p (-74) := lt_trans (edge87 g) h4
  have h12 : p (-62) < p (-74) := lt_trans h10 h11
  have h13 : p (-94) < p (-74) := lt_trans (edge82 g) h12
  have h14 : p (-54) < p (-74) := g.middle (-94) (-74) (-54) (-34) (by decide) h13 (edge72 g)
  have h15 : p (-54) < p (-50) := lt_trans h14 (edge79 g)
  have h16 : p (-62) < p (-56) := lt_trans h10 (edge12 g)
  have h17 : p (-92) < p (-74) := lt_trans (edge69 g) h2
  have h18 : p (-56) < p (-74) := g.middle (-92) (-74) (-56) (-38) (by decide) h17 (edge73 g)
  have h19 : p (-56) < p (-50) := lt_trans h18 (edge79 g)
  have h20 : p (-62) < p (-68) := g.first (-68) (-62) (-56) (-50) (by decide) h16 h19
  have h21 : p (-68) < p (-50) := lt_trans (edge70 g) h6
  have h22 : p (-68) < p (-86) := g.first (-86) (-68) (-50) (-32) (by decide) h21 (edge17 g)
  have h23 : p (-68) < p (-58) := lt_trans h22 (edge86 g)
  have h24 : p (-62) < p (-58) := lt_trans h20 h23
  have h25 : p (-54) < p (-58) := g.middle (-62) (-58) (-54) (-50) (by decide) h24 h15
  have h26 : p (-80) < p (-58) := lt_trans (edge85 g) h25
  have h27 : p (-61) < p (-46) := lt_trans (edge23 g) assumed
  have h28 : p (-61) < p (-76) := g.first (-76) (-61) (-46) (-31) (by decide) h27 (edge91 g)
  have h29 : p (-94) < p (-76) := lt_trans (edge38 g) h28
  have h30 : p (-58) < p (-76) := g.middle (-94) (-76) (-58) (-40) (by decide) h29 (edge25 g)
  have h31 : p (-58) < p (-36) := lt_trans h30 (edge21 g)
  have h32 : p (-80) < p (-102) := g.first (-102) (-80) (-58) (-36) (by decide) h26 h31
  have h33 : p (-94) < p (-68) := lt_trans (edge82 g) h20
  have h34 : p (-65) < p (-50) := lt_trans (edge2 g) h6
  have h35 : p (-65) < p (-80) := g.first (-80) (-65) (-50) (-35) (by decide) h34 (edge0 g)
  have h36 : p (-100) < p (-80) := lt_trans (edge74 g) h35
  have h37 : p (-60) < p (-80) := g.middle (-100) (-80) (-60) (-40) (by decide) h36 (edge22 g)
  have h38 : p (-92) < p (-80) := lt_trans (edge69 g) h37
  have h39 : p (-68) < p (-56) := lt_trans h22 (edge24 g)
  have h40 : p (-68) < p (-80) := g.middle (-92) (-80) (-68) (-56) (by decide) h38 h39
  have h41 : p (-94) < p (-80) := lt_trans h33 h40
  have h42 : p (-91) < p (-74) := lt_trans (edge83 g) h2
  have h43 : p (-57) < p (-74) := g.middle (-91) (-74) (-57) (-40) (by decide) h42 (edge80 g)
  have h44 : p (-57) < p (-51) := lt_trans h43 (edge18 g)
  have h45 : p (-45) < p (-51) := g.middle (-57) (-51) (-45) (-39) (by decide) h44 (edge90 g)
  have h46 : p (-66) < p (-51) := lt_trans (edge71 g) h45
  have h47 : p (-66) < p (-81) := g.first (-81) (-66) (-51) (-36) (by decide) h46 (edge77 g)
  have h48 : p (-66) < p (-52) := lt_trans h47 (edge75 g)
  have h49 : p (-66) < p (-80) := g.middle (-94) (-80) (-66) (-52) (by decide) h41 h48
  have h50 : p (-102) < p (-80) := lt_trans (edge78 g) h49
  exact lt_asymm h32 h50

private theorem edge93 (g : Grid p) : p (-77) < p (-53) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-53) < p (-29) := g.middle (-5) (-29) (-53) (-77) (by decide) (g.cut (-5) (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-53) (by decide))

private theorem edge94 (g : Grid p) : p (-47) < p (-31) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-31) < p (-15) := g.middle 1 (-15) (-31) (-47) (by decide) (g.cut 1 (-15) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-15) (-31) (by decide))

private theorem edge95 (g : Grid p) : p (-88) < p (-57) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-57) < p (-26) := g.middle 5 (-26) (-57) (-88) (by decide) (g.cut 5 (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-57) (by decide))

private theorem edge96 (g : Grid p) : p (-52) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-34) < p (-16) := g.middle 2 (-16) (-34) (-52) (by decide) (g.cut 2 (-16) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-16) (-34) (by decide))

private theorem edge97 (g : Grid p) : p (-63) < p (-44) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-44) < p (-25) := g.middle (-6) (-25) (-44) (-63) (by decide) (g.cut (-6) (-25) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-25) (-44) (by decide))

private theorem edge98 (g : Grid p) : p (-58) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-18) := g.middle 2 (-18) (-38) (-58) (by decide) (g.cut 2 (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-38) (by decide))

private theorem edge99 (g : Grid p) : p (-44) < p (-31) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-31) < p (-18) := g.middle (-5) (-18) (-31) (-44) (by decide) (g.cut (-5) (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-31) (by decide))

private theorem edge100 (g : Grid p) : p (-57) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-19) := g.middle 0 (-19) (-38) (-57) (by decide) (g.cut 0 (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-38) (by decide))

private theorem edge101 (g : Grid p) : p (-59) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-17) := g.middle 4 (-17) (-38) (-59) (by decide) (g.cut 4 (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-38) (by decide))

private theorem edge102 (g : Grid p) : p (-81) < p (-55) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-55) < p (-29) := g.middle (-3) (-29) (-55) (-81) (by decide) (g.cut (-3) (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-55) (by decide))

private theorem edge103 (g : Grid p) : p (-49) < p (-33) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-33) < p (-17) := g.middle (-1) (-17) (-33) (-49) (by decide) (g.cut (-1) (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-33) (by decide))

private theorem edge104 (g : Grid p) : p (-45) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-59) < p (-45) := lt_trans (edge101 g) assumed
  have h2 : p (-59) < p (-73) := g.first (-73) (-59) (-45) (-31) (by decide) h1 (edge13 g)
  have h3 : p (-91) < p (-73) := lt_trans (edge41 g) h2
  have h4 : p (-55) < p (-73) := g.middle (-91) (-73) (-55) (-37) (by decide) h3 (edge56 g)
  have h5 : p (-55) < p (-50) := lt_trans h4 (edge31 g)
  have h6 : p (-45) < p (-50) := g.middle (-55) (-50) (-45) (-40) (by decide) h5 (edge67 g)
  have h7 : p (-45) < p (-35) := lt_trans h6 (edge0 g)
  have h8 : p (-55) < p (-45) := lt_trans (edge9 g) assumed
  have h9 : p (-55) < p (-65) := g.first (-65) (-55) (-45) (-35) (by decide) h8 h7
  have h10 : p (-81) < p (-65) := lt_trans (edge102 g) h9
  have h11 : p (-58) < p (-45) := lt_trans (edge98 g) assumed
  have h12 : p (-58) < p (-71) := g.first (-71) (-58) (-45) (-32) (by decide) h11 (edge47 g)
  have h13 : p (-89) < p (-71) := lt_trans (edge61 g) h12
  have h14 : p (-53) < p (-71) := g.middle (-89) (-71) (-53) (-35) (by decide) h13 (edge59 g)
  have h15 : p (-53) < p (-49) := lt_trans h14 (edge60 g)
  have h16 : p (-45) < p (-49) := g.middle (-53) (-49) (-45) (-41) (by decide) h15 (edge58 g)
  have h17 : p (-65) < p (-49) := lt_trans (edge2 g) h16
  have h18 : p (-65) < p (-81) := g.first (-81) (-65) (-49) (-33) (by decide) h17 (edge103 g)
  exact lt_asymm h10 h18

private theorem edge105 (g : Grid p) : p (-69) < p (-45) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-45) < p (-21) := g.middle 3 (-21) (-45) (-69) (by decide) (g.cut 3 (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-45) (by decide))

private theorem edge106 (g : Grid p) : p (-52) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-35) < p (-18) := g.middle (-1) (-18) (-35) (-52) (by decide) (g.cut (-1) (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-35) (by decide))

private theorem edge107 (g : Grid p) : p (-77) < p (-50) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-23) := g.middle 4 (-23) (-50) (-77) (by decide) (g.cut 4 (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-50) (by decide))

private theorem edge108 (g : Grid p) : p (-62) < p (-43) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-43) < p (-24) := g.middle (-5) (-24) (-43) (-62) (by decide) (g.cut (-5) (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-43) (by decide))

private theorem edge109 (g : Grid p) : p (-71) < p (-46) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-46) < p (-21) := g.middle 4 (-21) (-46) (-71) (by decide) (g.cut 4 (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-46) (by decide))

private theorem edge110 (g : Grid p) : p (-54) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-36) < p (-18) := g.middle 0 (-18) (-36) (-54) (by decide) (g.cut 0 (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-36) (by decide))

private theorem edge111 (g : Grid p) : p (-70) < p (-45) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-45) < p (-20) := g.middle 5 (-20) (-45) (-70) (by decide) (g.cut 5 (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-45) (by decide))

private theorem edge112 (g : Grid p) : p (-79) < p (-53) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-53) < p (-27) := g.middle (-1) (-27) (-53) (-79) (by decide) (g.cut (-1) (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-53) (by decide))

private theorem edge113 (g : Grid p) : p (-60) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-16) := g.middle 6 (-16) (-38) (-60) (by decide) (g.cut 6 (-16) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-16) (-38) (by decide))

private theorem edge114 (g : Grid p) : p (-51) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-34) < p (-17) := g.middle 0 (-17) (-34) (-51) (by decide) (g.cut 0 (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-34) (by decide))

private theorem edge115 (g : Grid p) : p (-88) < p (-58) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-58) < p (-28) := g.middle 2 (-28) (-58) (-88) (by decide) (g.cut 2 (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-58) (by decide))

private theorem edge116 (g : Grid p) : p (-76) < p (-51) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-51) < p (-26) := g.middle (-1) (-26) (-51) (-76) (by decide) (g.cut (-1) (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-51) (by decide))

private theorem edge117 (g : Grid p) : p (-66) < p (-41) :=
  lt_trans (edge71 g) (edge58 g)

private theorem edge118 (g : Grid p) : p (-81) < p (-54) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-54) < p (-27) := g.middle 0 (-27) (-54) (-81) (by decide) (g.cut 0 (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-54) (by decide))

private theorem edge119 (g : Grid p) : p (-51) < p (-32) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-32) < p (-13) := g.middle 6 (-13) (-32) (-51) (by decide) (g.cut 6 (-13) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-13) (-32) (by decide))

private theorem edge120 (g : Grid p) : p (-54) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-37) < p (-20) := g.middle (-3) (-20) (-37) (-54) (by decide) (g.cut (-3) (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-37) (by decide))

private theorem edge121 (g : Grid p) : p (-89) < p (-59) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-59) < p (-29) := g.middle 1 (-29) (-59) (-89) (by decide) (g.cut 1 (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-59) (by decide))

private theorem edge122 (g : Grid p) : p (-80) < p (-53) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-53) < p (-26) := g.middle 1 (-26) (-53) (-80) (by decide) (g.cut 1 (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-53) (by decide))

private theorem edge123 (g : Grid p) : p (-60) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-41) < p (-22) := g.middle (-3) (-22) (-41) (-60) (by decide) (g.cut (-3) (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-41) (by decide))

private theorem edge124 (g : Grid p) : p (-48) < p (-31) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-31) < p (-14) := g.middle 3 (-14) (-31) (-48) (by decide) (g.cut 3 (-14) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-14) (-31) (by decide))

private theorem edge125 (g : Grid p) : p (-70) < p (-41) :=
  lt_trans (edge111 g) (edge58 g)

private theorem edge126 (g : Grid p) : p (-60) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-18) := g.middle 3 (-18) (-39) (-60) (by decide) (g.cut 3 (-18) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-18) (-39) (by decide))

private theorem edge127 (g : Grid p) : p (-61) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-41) < p (-21) := g.middle (-1) (-21) (-41) (-61) (by decide) (g.cut (-1) (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-41) (by decide))

private theorem edge128 (g : Grid p) : p (-53) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-37) < p (-21) := g.middle (-5) (-21) (-37) (-53) (by decide) (g.cut (-5) (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-37) (by decide))

private theorem edge129 (g : Grid p) : p (-46) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-60) < p (-46) := lt_trans (edge123 g) assumed
  have h2 : p (-60) < p (-74) := g.first (-74) (-60) (-46) (-32) (by decide) h1 (edge68 g)
  have h3 : p (-93) < p (-74) := lt_trans (edge81 g) h2
  have h4 : p (-55) < p (-74) := g.middle (-93) (-74) (-55) (-36) (by decide) h3 (edge76 g)
  have h5 : p (-55) < p (-48) := lt_trans h4 (edge5 g)
  have h6 : p (-61) < p (-46) := lt_trans (edge127 g) assumed
  have h7 : p (-61) < p (-76) := g.first (-76) (-61) (-46) (-31) (by decide) h6 (edge91 g)
  have h8 : p (-61) < p (-51) := lt_trans h7 (edge116 g)
  have h9 : p (-41) < p (-31) := lt_trans assumed (edge91 g)
  have h10 : p (-41) < p (-51) := g.middle (-61) (-51) (-41) (-31) (by decide) h8 h9
  have h11 : p (-41) < p (-34) := lt_trans h10 (edge114 g)
  have h12 : p (-41) < p (-48) := g.middle (-55) (-48) (-41) (-34) (by decide) h5 h11
  have h13 : p (-59) < p (-48) := lt_trans (edge28 g) h12
  have h14 : p (-70) < p (-51) := lt_trans (edge125 g) h10
  have h15 : p (-70) < p (-89) := g.first (-89) (-70) (-51) (-32) (by decide) h14 (edge119 g)
  have h16 : p (-70) < p (-59) := lt_trans h15 (edge121 g)
  have h17 : p (-37) < p (-48) := g.last (-70) (-59) (-48) (-37) (by decide) h16 h13
  have h18 : p (-54) < p (-48) := lt_trans (edge120 g) h17
  have h19 : p (-66) < p (-51) := lt_trans (edge117 g) h10
  have h20 : p (-66) < p (-81) := g.first (-81) (-66) (-51) (-36) (by decide) h19 (edge77 g)
  have h21 : p (-102) < p (-81) := lt_trans (edge78 g) h20
  have h22 : p (-60) < p (-81) := g.middle (-102) (-81) (-60) (-39) (by decide) h21 (edge126 g)
  have h23 : p (-60) < p (-54) := lt_trans h22 (edge118 g)
  have h24 : p (-42) < p (-48) := g.last (-60) (-54) (-48) (-42) (by decide) h23 h18
  have h25 : p (-42) < p (-31) := lt_trans h24 (edge124 g)
  have h26 : p (-64) < p (-48) := lt_trans (edge33 g) h12
  have h27 : p (-64) < p (-80) := g.first (-80) (-64) (-48) (-32) (by decide) h26 (edge3 g)
  have h28 : p (-64) < p (-53) := lt_trans h27 (edge122 g)
  have h29 : p (-42) < p (-53) := g.middle (-64) (-53) (-42) (-31) (by decide) h28 h25
  have h30 : p (-37) < p (-33) := lt_trans h17 (edge39 g)
  have h31 : p (-37) < p (-41) := g.middle (-45) (-41) (-37) (-33) (by decide) (edge58 g) h30
  have h32 : p (-41) < p (-42) := lt_trans assumed (edge92 g)
  have h33 : p (-37) < p (-42) := lt_trans h31 h32
  have h34 : p (-53) < p (-42) := lt_trans (edge128 g) h33
  exact lt_asymm h29 h34

private theorem edge130 (g : Grid p) : p (-46) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-31) := lt_trans assumed (edge91 g)
  have h2 : p (-45) < p (-52) := g.first (-52) (-45) (-38) (-31) (by decide) (edge104 g) h1
  have h3 : p (-70) < p (-52) := lt_trans (edge111 g) h2
  have h4 : p (-70) < p (-88) := g.first (-88) (-70) (-52) (-34) (by decide) h3 (edge96 g)
  have h5 : p (-70) < p (-58) := lt_trans h4 (edge115 g)
  have h6 : p (-58) < p (-46) := lt_trans (edge98 g) assumed
  have h7 : p (-34) < p (-46) := g.last (-70) (-58) (-46) (-34) (by decide) h5 h6
  have h8 : p (-51) < p (-46) := lt_trans (edge114 g) h7
  have h9 : p (-60) < p (-46) := lt_trans (edge113 g) assumed
  have h10 : p (-60) < p (-74) := g.first (-74) (-60) (-46) (-32) (by decide) h9 (edge68 g)
  have h11 : p (-92) < p (-74) := lt_trans (edge69 g) h10
  have h12 : p (-56) < p (-74) := g.middle (-92) (-74) (-56) (-38) (by decide) h11 (edge73 g)
  have h13 : p (-56) < p (-51) := lt_trans h12 (edge18 g)
  have h14 : p (-46) < p (-51) := g.middle (-56) (-51) (-46) (-41) (by decide) h13 (edge129 g)
  exact lt_asymm h8 h14

private theorem edge131 (g : Grid p) : p (-77) < p (-51) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-51) < p (-25) := g.middle 1 (-25) (-51) (-77) (by decide) (g.cut 1 (-25) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-25) (-51) (by decide))

private theorem edge132 (g : Grid p) : p (-63) < p (-43) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-43) < p (-23) := g.middle (-3) (-23) (-43) (-63) (by decide) (g.cut (-3) (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-43) (by decide))

private theorem edge133 (g : Grid p) : p (-65) < p (-43) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-43) < p (-21) := g.middle 1 (-21) (-43) (-65) (by decide) (g.cut 1 (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-43) (by decide))

private theorem edge134 (g : Grid p) : p (-79) < p (-54) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-54) < p (-29) := g.middle (-4) (-29) (-54) (-79) (by decide) (g.cut (-4) (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-54) (by decide))

private theorem edge135 (g : Grid p) : p (-47) < p (-32) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-32) < p (-17) := g.middle (-2) (-17) (-32) (-47) (by decide) (g.cut (-2) (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-32) (by decide))

private theorem edge136 (g : Grid p) : p (-72) < p (-46) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-46) < p (-20) := g.middle 6 (-20) (-46) (-72) (by decide) (g.cut 6 (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-46) (by decide))

private theorem edge137 (g : Grid p) : p (-96) < p (-62) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-62) < p (-28) := g.middle 6 (-28) (-62) (-96) (by decide) (g.cut 6 (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-62) (by decide))

private theorem edge138 (g : Grid p) : p (-54) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-22) := g.middle (-6) (-22) (-38) (-54) (by decide) (g.cut (-6) (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-38) (by decide))

private theorem edge139 (g : Grid p) : p (-95) < p (-62) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-62) < p (-29) := g.middle 4 (-29) (-62) (-95) (by decide) (g.cut 4 (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-62) (by decide))

private theorem edge140 (g : Grid p) : p (-58) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-37) < p (-16) := g.middle 5 (-16) (-37) (-58) (by decide) (g.cut 5 (-16) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-16) (-37) (by decide))

private theorem edge141 (g : Grid p) : p (-45) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-58) < p (-45) := lt_trans (edge140 g) assumed
  have h2 : p (-58) < p (-71) := g.first (-71) (-58) (-45) (-32) (by decide) h1 (edge47 g)
  have h3 : p (-89) < p (-71) := lt_trans (edge61 g) h2
  have h4 : p (-53) < p (-71) := g.middle (-89) (-71) (-53) (-35) (by decide) h3 (edge59 g)
  have h5 : p (-53) < p (-49) := lt_trans h4 (edge60 g)
  have h6 : p (-45) < p (-49) := g.middle (-53) (-49) (-45) (-41) (by decide) h5 (edge58 g)
  have h7 : p (-45) < p (-34) := lt_trans h6 (edge27 g)
  have h8 : p (-56) < p (-45) := lt_trans (edge32 g) assumed
  have h9 : p (-56) < p (-67) := g.first (-67) (-56) (-45) (-34) (by decide) h8 h7
  have h10 : p (-85) < p (-67) := lt_trans (edge49 g) h9
  have h11 : p (-67) < p (-49) := lt_trans (edge26 g) h6
  have h12 : p (-67) < p (-85) := g.first (-85) (-67) (-49) (-31) (by decide) h11 (edge29 g)
  exact lt_asymm h10 h12

private theorem edge142 (g : Grid p) : p (-72) < p (-48) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-48) < p (-24) := g.middle 0 (-24) (-48) (-72) (by decide) (g.cut 0 (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-48) (by decide))

private theorem edge143 (g : Grid p) : p (-82) < p (-53) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-53) < p (-24) := g.middle 5 (-24) (-53) (-82) (by decide) (g.cut 5 (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-53) (by decide))

private theorem edge144 (g : Grid p) : p (-76) < p (-49) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-22) := g.middle 5 (-22) (-49) (-76) (by decide) (g.cut 5 (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-49) (by decide))

private theorem edge145 (g : Grid p) : p (-57) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-36) < p (-15) := g.middle 6 (-15) (-36) (-57) (by decide) (g.cut 6 (-15) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-15) (-36) (by decide))

private theorem edge146 (g : Grid p) : p (-71) < p (-47) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-47) < p (-23) := g.middle 1 (-23) (-47) (-71) (by decide) (g.cut 1 (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-47) (by decide))

private theorem edge147 (g : Grid p) : p (-97) < p (-63) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-63) < p (-29) := g.middle 5 (-29) (-63) (-97) (by decide) (g.cut 5 (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-63) (by decide))

private theorem edge148 (g : Grid p) : p (-75) < p (-48) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-48) < p (-21) := g.middle 6 (-21) (-48) (-75) (by decide) (g.cut 6 (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-48) (by decide))

private theorem edge149 (g : Grid p) : p (-82) < p (-54) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-54) < p (-26) := g.middle 2 (-26) (-54) (-82) (by decide) (g.cut 2 (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-54) (by decide))

private theorem edge150 (g : Grid p) : p (-53) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-36) < p (-19) := g.middle (-2) (-19) (-36) (-53) (by decide) (g.cut (-2) (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-36) (by decide))

private theorem edge151 (g : Grid p) : p (-77) < p (-52) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-27) := g.middle (-2) (-27) (-52) (-77) (by decide) (g.cut (-2) (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-52) (by decide))

private theorem edge152 (g : Grid p) : p (-69) < p (-48) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-48) < p (-27) := g.middle (-6) (-27) (-48) (-69) (by decide) (g.cut (-6) (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-48) (by decide))

private theorem edge153 (g : Grid p) : p (-81) < p (-53) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-53) < p (-25) := g.middle 3 (-25) (-53) (-81) (by decide) (g.cut 3 (-25) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-25) (-53) (by decide))

private theorem edge154 (g : Grid p) : p (-45) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-51) < p (-45) := lt_trans (edge77 g) assumed
  have h2 : p (-51) < p (-57) := g.first (-57) (-51) (-45) (-39) (by decide) h1 (edge90 g)
  have h3 : p (-53) < p (-45) := lt_trans (edge150 g) assumed
  have h4 : p (-53) < p (-61) := g.first (-61) (-53) (-45) (-37) (by decide) h3 (edge141 g)
  have h5 : p (-80) < p (-61) := lt_trans (edge122 g) h4
  have h6 : p (-80) < p (-99) := g.first (-99) (-80) (-61) (-42) (by decide) h5 (edge23 g)
  have h7 : p (-80) < p (-64) := lt_trans h6 (edge45 g)
  have h8 : p (-48) < p (-64) := g.middle (-80) (-64) (-48) (-32) (by decide) h7 (edge3 g)
  have h9 : p (-75) < p (-64) := lt_trans (edge148 g) h8
  have h10 : p (-53) < p (-42) := lt_trans h4 (edge23 g)
  have h11 : p (-53) < p (-64) := g.middle (-75) (-64) (-53) (-42) (by decide) h9 h10
  have h12 : p (-53) < p (-44) := lt_trans h11 (edge10 g)
  have h13 : p (-52) < p (-45) := lt_trans (edge20 g) assumed
  have h14 : p (-52) < p (-59) := g.first (-59) (-52) (-45) (-38) (by decide) h13 (edge104 g)
  have h15 : p (-77) < p (-59) := lt_trans (edge151 g) h14
  have h16 : p (-77) < p (-95) := g.first (-95) (-77) (-59) (-41) (by decide) h15 (edge28 g)
  have h17 : p (-77) < p (-62) := lt_trans h16 (edge139 g)
  have h18 : p (-47) < p (-62) := g.middle (-77) (-62) (-47) (-32) (by decide) h17 (edge135 g)
  have h19 : p (-71) < p (-62) := lt_trans (edge146 g) h18
  have h20 : p (-53) < p (-62) := g.middle (-71) (-62) (-53) (-44) (by decide) h19 h12
  have h21 : p (-81) < p (-62) := lt_trans (edge153 g) h20
  have h22 : p (-81) < p (-100) := g.first (-100) (-81) (-62) (-43) (by decide) h21 (edge108 g)
  have h23 : p (-81) < p (-65) := lt_trans h22 (edge74 g)
  have h24 : p (-49) < p (-65) := g.middle (-81) (-65) (-49) (-33) (by decide) h23 (edge103 g)
  have h25 : p (-49) < p (-45) := lt_trans h24 (edge2 g)
  have h26 : p (-37) < p (-41) := g.last (-49) (-45) (-41) (-37) (by decide) h25 (edge58 g)
  have h27 : p (-37) < p (-33) := g.middle (-29) (-33) (-37) (-41) (by decide) (g.cut (-29) (-33) (by decide)) h26
  have h28 : p (-45) < p (-33) := lt_trans (edge141 g) h27
  have h29 : p (-57) < p (-45) := lt_trans (edge145 g) assumed
  have h30 : p (-57) < p (-69) := g.first (-69) (-57) (-45) (-33) (by decide) h29 h28
  have h31 : p (-57) < p (-48) := lt_trans h30 (edge152 g)
  have h32 : p (-51) < p (-48) := lt_trans h2 h31
  have h33 : p (-76) < p (-65) := lt_trans (edge144 g) h24
  have h34 : p (-78) < p (-59) := lt_trans (edge7 g) h14
  have h35 : p (-78) < p (-97) := g.first (-97) (-78) (-59) (-40) (by decide) h34 (edge62 g)
  have h36 : p (-78) < p (-63) := lt_trans h35 (edge147 g)
  have h37 : p (-48) < p (-63) := g.middle (-78) (-63) (-48) (-33) (by decide) h36 (edge39 g)
  have h38 : p (-72) < p (-63) := lt_trans (edge142 g) h37
  have h39 : p (-54) < p (-45) := lt_trans (edge110 g) assumed
  have h40 : p (-54) < p (-63) := g.middle (-72) (-63) (-54) (-45) (by decide) h38 h39
  have h41 : p (-54) < p (-43) := lt_trans h40 (edge132 g)
  have h42 : p (-54) < p (-65) := g.middle (-76) (-65) (-54) (-43) (by decide) h33 h41
  have h43 : p (-82) < p (-65) := lt_trans (edge149 g) h42
  have h44 : p (-48) < p (-65) := g.middle (-82) (-65) (-48) (-31) (by decide) h43 (edge124 g)
  have h45 : p (-48) < p (-45) := lt_trans h44 (edge2 g)
  have h46 : p (-82) < p (-62) := lt_trans (edge143 g) h20
  have h47 : p (-82) < p (-102) := g.first (-102) (-82) (-62) (-42) (by decide) h46 (edge84 g)
  have h48 : p (-82) < p (-66) := lt_trans h47 (edge78 g)
  have h49 : p (-50) < p (-66) := g.middle (-82) (-66) (-50) (-34) (by decide) h48 (edge48 g)
  have h50 : p (-50) < p (-46) := lt_trans h49 (edge16 g)
  have h51 : p (-74) < p (-57) := lt_trans (edge18 g) h2
  have h52 : p (-74) < p (-91) := g.first (-91) (-74) (-57) (-40) (by decide) h51 (edge80 g)
  have h53 : p (-74) < p (-60) := lt_trans h52 (edge83 g)
  have h54 : p (-46) < p (-60) := g.middle (-74) (-60) (-46) (-32) (by decide) h53 (edge68 g)
  have h55 : p (-46) < p (-42) := lt_trans h54 (edge53 g)
  have h56 : p (-38) < p (-42) := g.last (-50) (-46) (-42) (-38) (by decide) h50 h55
  have h57 : p (-45) < p (-42) := lt_trans (edge104 g) h56
  have h58 : p (-48) < p (-51) := g.first (-51) (-48) (-45) (-42) (by decide) h45 h57
  exact lt_asymm h32 h58

private theorem edge155 (g : Grid p) : p (-46) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-46) := lt_trans (edge48 g) assumed
  have h2 : p (-38) < p (-42) := g.last (-50) (-46) (-42) (-38) (by decide) h1 (edge92 g)
  have h3 : p (-34) < p (-38) := lt_trans assumed (edge130 g)
  have h4 : p (-42) < p (-38) := g.last (-30) (-34) (-38) (-42) (by decide) (g.cut (-30) (-34) (by decide)) h3
  exact lt_asymm h2 h4

private theorem edge156 (g : Grid p) : p (-47) < p (-43) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-63) < p (-47) := lt_trans (edge132 g) assumed
  have h2 : p (-63) < p (-79) := g.first (-79) (-63) (-47) (-31) (by decide) h1 (edge94 g)
  have h3 : p (-63) < p (-54) := lt_trans h2 (edge134 g)
  have h4 : p (-45) < p (-54) := g.middle (-63) (-54) (-45) (-36) (by decide) h3 (edge154 g)
  have h5 : p (-70) < p (-54) := lt_trans (edge111 g) h4
  have h6 : p (-70) < p (-86) := g.first (-86) (-70) (-54) (-38) (by decide) h5 (edge138 g)
  have h7 : p (-70) < p (-58) := lt_trans h6 (edge86 g)
  have h8 : p (-46) < p (-58) := g.middle (-70) (-58) (-46) (-34) (by decide) h7 (edge155 g)
  have h9 : p (-71) < p (-58) := lt_trans (edge109 g) h8
  have h10 : p (-45) < p (-58) := g.middle (-71) (-58) (-45) (-32) (by decide) h9 (edge47 g)
  have h11 : p (-65) < p (-58) := lt_trans (edge2 g) h10
  have h12 : p (-62) < p (-47) := lt_trans (edge108 g) assumed
  have h13 : p (-62) < p (-77) := g.first (-77) (-62) (-47) (-32) (by decide) h12 (edge135 g)
  have h14 : p (-96) < p (-77) := lt_trans (edge137 g) h13
  have h15 : p (-58) < p (-77) := g.middle (-96) (-77) (-58) (-39) (by decide) h14 (edge89 g)
  have h16 : p (-58) < p (-51) := lt_trans h15 (edge131 g)
  have h17 : p (-65) < p (-72) := g.first (-72) (-65) (-58) (-51) (by decide) h11 h16
  have h18 : p (-65) < p (-54) := lt_trans (edge2 g) h4
  have h19 : p (-43) < p (-32) := lt_trans assumed (edge135 g)
  have h20 : p (-43) < p (-54) := g.middle (-65) (-54) (-43) (-32) (by decide) h18 h19
  have h21 : p (-62) < p (-54) := lt_trans (edge108 g) h20
  have h22 : p (-46) < p (-54) := g.middle (-62) (-54) (-46) (-38) (by decide) h21 (edge130 g)
  have h23 : p (-72) < p (-54) := lt_trans (edge136 g) h22
  have h24 : p (-72) < p (-90) := g.first (-90) (-72) (-54) (-36) (by decide) h23 (edge110 g)
  have h25 : p (-72) < p (-60) := lt_trans h24 (edge14 g)
  have h26 : p (-65) < p (-60) := lt_trans h17 h25
  have h27 : p (-89) < p (-77) := lt_trans (edge61 g) h15
  have h28 : p (-63) < p (-53) := lt_trans h2 (edge112 g)
  have h29 : p (-43) < p (-33) := lt_trans assumed (edge55 g)
  have h30 : p (-43) < p (-53) := g.middle (-63) (-53) (-43) (-33) (by decide) h28 h29
  have h31 : p (-65) < p (-53) := lt_trans (edge133 g) h30
  have h32 : p (-65) < p (-77) := g.middle (-89) (-77) (-65) (-53) (by decide) h27 h31
  have h33 : p (-65) < p (-50) := lt_trans h32 (edge107 g)
  have h34 : p (-65) < p (-80) := g.first (-80) (-65) (-50) (-35) (by decide) h33 (edge0 g)
  have h35 : p (-100) < p (-80) := lt_trans (edge74 g) h34
  have h36 : p (-60) < p (-80) := g.middle (-100) (-80) (-60) (-40) (by decide) h35 (edge22 g)
  have h37 : p (-60) < p (-55) := lt_trans h36 (edge30 g)
  have h38 : p (-50) < p (-55) := g.last (-65) (-60) (-55) (-50) (by decide) h26 h37
  have h39 : p (-50) < p (-38) := lt_trans h38 (edge9 g)
  have h40 : p (-62) < p (-50) := lt_trans h13 (edge107 g)
  have h41 : p (-62) < p (-74) := g.first (-74) (-62) (-50) (-38) (by decide) h40 h39
  have h42 : p (-94) < p (-74) := lt_trans (edge82 g) h41
  have h43 : p (-54) < p (-74) := g.middle (-94) (-74) (-54) (-34) (by decide) h42 (edge72 g)
  have h44 : p (-74) < p (-55) := lt_trans (edge79 g) h38
  have h45 : p (-74) < p (-93) := g.first (-93) (-74) (-55) (-36) (by decide) h44 (edge76 g)
  have h46 : p (-60) < p (-54) := lt_trans h36 (edge85 g)
  have h47 : p (-93) < p (-54) := lt_trans (edge81 g) h46
  have h48 : p (-74) < p (-54) := lt_trans h45 h47
  exact lt_asymm h43 h48

private theorem edge157 (g : Grid p) : p (-93) < p (-61) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-61) < p (-29) := g.middle 3 (-29) (-61) (-93) (by decide) (g.cut 3 (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-61) (by decide))

private theorem edge158 (g : Grid p) : p (-61) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-17) := g.middle 5 (-17) (-39) (-61) (by decide) (g.cut 5 (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-39) (by decide))

private theorem edge159 (g : Grid p) : p (-63) < p (-42) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-42) < p (-21) := g.middle 0 (-21) (-42) (-63) (by decide) (g.cut 0 (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-42) (by decide))

private theorem edge160 (g : Grid p) : p (-52) < p (-33) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-33) < p (-14) := g.middle 5 (-14) (-33) (-52) (by decide) (g.cut 5 (-14) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-14) (-33) (by decide))

private theorem edge161 (g : Grid p) : p (-75) < p (-50) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-25) := g.middle 0 (-25) (-50) (-75) (by decide) (g.cut 0 (-25) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-25) (-50) (by decide))

private theorem edge162 (g : Grid p) : p (-57) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-21) := g.middle (-3) (-21) (-39) (-57) (by decide) (g.cut (-3) (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-39) (by decide))

private theorem edge163 (g : Grid p) : p (-86) < p (-57) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-57) < p (-28) := g.middle 1 (-28) (-57) (-86) (by decide) (g.cut 1 (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-57) (by decide))

private theorem edge164 (g : Grid p) : p (-64) < p (-42) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-42) < p (-20) := g.middle 2 (-20) (-42) (-64) (by decide) (g.cut 2 (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-42) (by decide))

private theorem edge165 (g : Grid p) : p (-71) < p (-42) :=
  lt_trans (edge109 g) (edge92 g)

private theorem edge166 (g : Grid p) : p (-75) < p (-49) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-23) := g.middle 3 (-23) (-49) (-75) (by decide) (g.cut 3 (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-49) (by decide))

private theorem edge167 (g : Grid p) : p (-47) < p (-42) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-63) < p (-47) := lt_trans (edge159 g) assumed
  have h2 : p (-63) < p (-79) := g.first (-79) (-63) (-47) (-31) (by decide) h1 (edge94 g)
  have h3 : p (-63) < p (-54) := lt_trans h2 (edge134 g)
  have h4 : p (-45) < p (-54) := g.middle (-63) (-54) (-45) (-36) (by decide) h3 (edge154 g)
  have h5 : p (-70) < p (-54) := lt_trans (edge111 g) h4
  have h6 : p (-70) < p (-86) := g.first (-86) (-70) (-54) (-38) (by decide) h5 (edge138 g)
  have h7 : p (-70) < p (-57) := lt_trans h6 (edge163 g)
  have h8 : p (-44) < p (-57) := g.middle (-70) (-57) (-44) (-31) (by decide) h7 (edge99 g)
  have h9 : p (-64) < p (-57) := lt_trans (edge10 g) h8
  have h10 : p (-61) < p (-47) := lt_trans (edge23 g) assumed
  have h11 : p (-61) < p (-75) := g.first (-75) (-61) (-47) (-33) (by decide) h10 (edge55 g)
  have h12 : p (-93) < p (-75) := lt_trans (edge157 g) h11
  have h13 : p (-57) < p (-75) := g.middle (-93) (-75) (-57) (-39) (by decide) h12 (edge162 g)
  have h14 : p (-57) < p (-50) := lt_trans h13 (edge161 g)
  have h15 : p (-64) < p (-71) := g.first (-71) (-64) (-57) (-50) (by decide) h9 h14
  have h16 : p (-62) < p (-47) := lt_trans (edge84 g) assumed
  have h17 : p (-62) < p (-77) := g.first (-77) (-62) (-47) (-32) (by decide) h16 (edge135 g)
  have h18 : p (-62) < p (-52) := lt_trans h17 (edge151 g)
  have h19 : p (-42) < p (-32) := lt_trans assumed (edge135 g)
  have h20 : p (-42) < p (-52) := g.middle (-62) (-52) (-42) (-32) (by decide) h18 h19
  have h21 : p (-71) < p (-52) := lt_trans (edge165 g) h20
  have h22 : p (-71) < p (-90) := g.first (-90) (-71) (-52) (-33) (by decide) h21 (edge160 g)
  have h23 : p (-71) < p (-59) := lt_trans h22 (edge63 g)
  have h24 : p (-64) < p (-59) := lt_trans h15 h23
  have h25 : p (-94) < p (-75) := lt_trans (edge38 g) h11
  have h26 : p (-56) < p (-75) := g.middle (-94) (-75) (-56) (-37) (by decide) h25 (edge32 g)
  have h27 : p (-56) < p (-49) := lt_trans h26 (edge166 g)
  have h28 : p (-42) < p (-35) := lt_trans h20 (edge106 g)
  have h29 : p (-42) < p (-49) := g.middle (-56) (-49) (-42) (-35) (by decide) h27 h28
  have h30 : p (-60) < p (-49) := lt_trans (edge53 g) h29
  have h31 : p (-71) < p (-60) := lt_trans h22 (edge14 g)
  have h32 : p (-38) < p (-49) := g.last (-71) (-60) (-49) (-38) (by decide) h31 h30
  have h33 : p (-54) < p (-49) := lt_trans (edge138 g) h32
  have h34 : p (-54) < p (-59) := g.middle (-64) (-59) (-54) (-49) (by decide) h24 h33
  have h35 : p (-64) < p (-49) := lt_trans (edge164 g) h29
  have h36 : p (-64) < p (-79) := g.first (-79) (-64) (-49) (-34) (by decide) h35 (edge27 g)
  have h37 : p (-99) < p (-79) := lt_trans (edge45 g) h36
  have h38 : p (-59) < p (-79) := g.middle (-99) (-79) (-59) (-39) (by decide) h37 (edge88 g)
  have h39 : p (-59) < p (-54) := lt_trans h38 (edge134 g)
  exact lt_asymm h34 h39

private theorem edge168 (g : Grid p) : p (-51) < p (-33) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-33) < p (-15) := g.middle 3 (-15) (-33) (-51) (by decide) (g.cut 3 (-15) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-15) (-33) (by decide))

private theorem edge169 (g : Grid p) : p (-87) < p (-58) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-58) < p (-29) := g.middle 0 (-29) (-58) (-87) (by decide) (g.cut 0 (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-58) (by decide))

private theorem edge170 (g : Grid p) : p (-47) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-39) < p (-33) := lt_trans assumed (edge55 g)
  have h2 : p (-45) < p (-51) := g.first (-51) (-45) (-39) (-33) (by decide) (edge90 g) h1
  have h3 : p (-69) < p (-51) := lt_trans (edge105 g) h2
  have h4 : p (-69) < p (-87) := g.first (-87) (-69) (-51) (-33) (by decide) h3 (edge168 g)
  have h5 : p (-69) < p (-58) := lt_trans h4 (edge169 g)
  have h6 : p (-58) < p (-47) := lt_trans (edge89 g) assumed
  have h7 : p (-36) < p (-47) := g.last (-69) (-58) (-47) (-36) (by decide) h5 h6
  have h8 : p (-52) < p (-47) := lt_trans (edge20 g) h7
  have h9 : p (-61) < p (-47) := lt_trans (edge158 g) assumed
  have h10 : p (-61) < p (-75) := g.first (-75) (-61) (-47) (-33) (by decide) h9 (edge55 g)
  have h11 : p (-93) < p (-75) := lt_trans (edge157 g) h10
  have h12 : p (-57) < p (-75) := g.middle (-93) (-75) (-57) (-39) (by decide) h11 (edge162 g)
  have h13 : p (-57) < p (-52) := lt_trans h12 (edge34 g)
  have h14 : p (-47) < p (-52) := g.middle (-57) (-52) (-47) (-42) (by decide) h13 (edge167 g)
  exact lt_asymm h8 h14

private theorem edge171 (g : Grid p) : p (-79) < p (-51) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-51) < p (-23) := g.middle 5 (-23) (-51) (-79) (by decide) (g.cut 5 (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-51) (by decide))

private theorem edge172 (g : Grid p) : p (-47) < p (-38) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-38) < p (-31) := lt_trans assumed (edge94 g)
  have h2 : p (-45) < p (-52) := g.first (-52) (-45) (-38) (-31) (by decide) (edge104 g) h1
  have h3 : p (-70) < p (-52) := lt_trans (edge111 g) h2
  have h4 : p (-70) < p (-88) := g.first (-88) (-70) (-52) (-34) (by decide) h3 (edge96 g)
  have h5 : p (-70) < p (-57) := lt_trans h4 (edge95 g)
  have h6 : p (-44) < p (-57) := g.middle (-70) (-57) (-44) (-31) (by decide) h5 (edge99 g)
  have h7 : p (-57) < p (-47) := lt_trans (edge100 g) assumed
  have h8 : p (-44) < p (-47) := lt_trans h6 h7
  have h9 : p (-63) < p (-47) := lt_trans (edge97 g) h8
  have h10 : p (-63) < p (-79) := g.first (-79) (-63) (-47) (-31) (by decide) h9 (edge94 g)
  have h11 : p (-63) < p (-51) := lt_trans h10 (edge171 g)
  have h12 : p (-69) < p (-52) := lt_trans (edge105 g) h2
  have h13 : p (-69) < p (-86) := g.first (-86) (-69) (-52) (-35) (by decide) h12 (edge106 g)
  have h14 : p (-69) < p (-58) := lt_trans h13 (edge86 g)
  have h15 : p (-58) < p (-47) := lt_trans (edge98 g) assumed
  have h16 : p (-36) < p (-47) := g.last (-69) (-58) (-47) (-36) (by decide) h14 h15
  have h17 : p (-51) < p (-47) := lt_trans (edge77 g) h16
  have h18 : p (-51) < p (-55) := g.first (-55) (-51) (-47) (-43) (by decide) h17 (edge156 g)
  have h19 : p (-55) < p (-47) := lt_trans (edge9 g) assumed
  have h20 : p (-55) < p (-63) := g.first (-63) (-55) (-47) (-39) (by decide) h19 (edge170 g)
  have h21 : p (-51) < p (-63) := lt_trans h18 h20
  exact lt_asymm h11 h21

private theorem edge173 (g : Grid p) : p (-61) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-40) < p (-19) := g.middle 2 (-19) (-40) (-61) (by decide) (g.cut 2 (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-40) (by decide))

private theorem edge174 (g : Grid p) : p (-46) < p (-40) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-61) < p (-46) := lt_trans (edge173 g) assumed
  have h2 : p (-61) < p (-76) := g.first (-76) (-61) (-46) (-31) (by decide) h1 (edge91 g)
  have h3 : p (-93) < p (-76) := lt_trans (edge157 g) h2
  have h4 : p (-40) < p (-42) := lt_trans assumed (edge92 g)
  have h5 : p (-59) < p (-42) := lt_trans (edge62 g) h4
  have h6 : p (-59) < p (-76) := g.middle (-93) (-76) (-59) (-42) (by decide) h3 h5
  have h7 : p (-59) < p (-52) := lt_trans h6 (edge19 g)
  have h8 : p (-45) < p (-52) := g.middle (-59) (-52) (-45) (-38) (by decide) h7 (edge104 g)
  have h9 : p (-70) < p (-52) := lt_trans (edge111 g) h8
  have h10 : p (-70) < p (-88) := g.first (-88) (-70) (-52) (-34) (by decide) h9 (edge96 g)
  have h11 : p (-70) < p (-58) := lt_trans h10 (edge115 g)
  have h12 : p (-60) < p (-46) := lt_trans (edge22 g) assumed
  have h13 : p (-60) < p (-74) := g.first (-74) (-60) (-46) (-32) (by decide) h12 (edge68 g)
  have h14 : p (-92) < p (-74) := lt_trans (edge69 g) h13
  have h15 : p (-56) < p (-74) := g.middle (-92) (-74) (-56) (-38) (by decide) h14 (edge73 g)
  have h16 : p (-56) < p (-51) := lt_trans h15 (edge18 g)
  have h17 : p (-46) < p (-51) := g.middle (-56) (-51) (-46) (-41) (by decide) h16 (edge129 g)
  have h18 : p (-46) < p (-34) := lt_trans h17 (edge114 g)
  have h19 : p (-58) < p (-46) := lt_trans (edge25 g) assumed
  have h20 : p (-58) < p (-70) := g.first (-70) (-58) (-46) (-34) (by decide) h19 h18
  exact lt_asymm h11 h20

private theorem edge175 (g : Grid p) : p (-62) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-41) < p (-20) := g.middle 1 (-20) (-41) (-62) (by decide) (g.cut 1 (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-41) (by decide))

private theorem edge176 (g : Grid p) : p (-47) < p (-41) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-62) < p (-47) := lt_trans (edge175 g) assumed
  have h2 : p (-62) < p (-77) := g.first (-77) (-62) (-47) (-32) (by decide) h1 (edge135 g)
  have h3 : p (-96) < p (-77) := lt_trans (edge137 g) h2
  have h4 : p (-58) < p (-77) := g.middle (-96) (-77) (-58) (-39) (by decide) h3 (edge89 g)
  have h5 : p (-58) < p (-52) := lt_trans h4 (edge151 g)
  have h6 : p (-46) < p (-52) := g.middle (-58) (-52) (-46) (-40) (by decide) h5 (edge174 g)
  have h7 : p (-71) < p (-52) := lt_trans (edge109 g) h6
  have h8 : p (-71) < p (-90) := g.first (-90) (-71) (-52) (-33) (by decide) h7 (edge160 g)
  have h9 : p (-71) < p (-59) := lt_trans h8 (edge63 g)
  have h10 : p (-61) < p (-47) := lt_trans (edge127 g) assumed
  have h11 : p (-61) < p (-75) := g.first (-75) (-61) (-47) (-33) (by decide) h10 (edge55 g)
  have h12 : p (-93) < p (-75) := lt_trans (edge157 g) h11
  have h13 : p (-57) < p (-75) := g.middle (-93) (-75) (-57) (-39) (by decide) h12 (edge162 g)
  have h14 : p (-57) < p (-52) := lt_trans h13 (edge34 g)
  have h15 : p (-47) < p (-52) := g.middle (-57) (-52) (-47) (-42) (by decide) h14 (edge167 g)
  have h16 : p (-47) < p (-35) := lt_trans h15 (edge106 g)
  have h17 : p (-59) < p (-47) := lt_trans (edge28 g) assumed
  have h18 : p (-59) < p (-71) := g.first (-71) (-59) (-47) (-35) (by decide) h17 h16
  exact lt_asymm h9 h18

private theorem edge177 (g : Grid p) : p (-82) < p (-34) :=
  lt_trans (edge149 g) (edge72 g)

private theorem edge178 (g : Grid p) : p (-47) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-82) < p (-47) := lt_trans (edge177 g) assumed
  have h2 : p (-53) < p (-47) := lt_trans (edge15 g) assumed
  have h3 : p (-53) < p (-59) := g.first (-59) (-53) (-47) (-41) (by decide) h2 (edge176 g)
  have h4 : p (-77) < p (-59) := lt_trans (edge93 g) h3
  have h5 : p (-77) < p (-95) := g.first (-95) (-77) (-59) (-41) (by decide) h4 (edge28 g)
  have h6 : p (-77) < p (-62) := lt_trans h5 (edge139 g)
  have h7 : p (-47) < p (-62) := g.middle (-77) (-62) (-47) (-32) (by decide) h6 (edge135 g)
  have h8 : p (-82) < p (-62) := lt_trans h1 h7
  have h9 : p (-34) < p (-38) := lt_trans assumed (edge172 g)
  have h10 : p (-42) < p (-38) := g.last (-30) (-34) (-38) (-42) (by decide) (g.cut (-30) (-34) (by decide)) h9
  have h11 : p (-46) < p (-50) := g.first (-50) (-46) (-42) (-38) (by decide) (edge92 g) h10
  have h12 : p (-66) < p (-50) := lt_trans (edge16 g) h11
  have h13 : p (-66) < p (-82) := g.first (-82) (-66) (-50) (-34) (by decide) h12 (edge48 g)
  have h14 : p (-102) < p (-82) := lt_trans (edge78 g) h13
  have h15 : p (-62) < p (-82) := g.middle (-102) (-82) (-62) (-42) (by decide) h14 (edge84 g)
  exact lt_asymm h8 h15

private theorem edge179 (g : Grid p) : p (-78) < p (-50) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-22) := g.middle 6 (-22) (-50) (-78) (by decide) (g.cut 6 (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-50) (by decide))

private theorem edge180 (g : Grid p) : p (-78) < p (-53) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-53) < p (-28) := g.middle (-3) (-28) (-53) (-78) (by decide) (g.cut (-3) (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-53) (by decide))

private theorem edge181 (g : Grid p) : p (-65) < p (-44) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-44) < p (-23) := g.middle (-2) (-23) (-44) (-65) (by decide) (g.cut (-2) (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-44) (by decide))

private theorem edge182 (g : Grid p) : p (-48) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-34) < p (-20) := g.middle (-6) (-20) (-34) (-48) (by decide) (g.cut (-6) (-20) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-20) (-34) (by decide))

private theorem edge183 (g : Grid p) : p (-70) < p (-47) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-47) < p (-24) := g.middle (-1) (-24) (-47) (-70) (by decide) (g.cut (-1) (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-47) (by decide))

private theorem edge184 (g : Grid p) : p (-78) < p (-51) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-51) < p (-24) := g.middle 3 (-24) (-51) (-78) (by decide) (g.cut 3 (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-51) (by decide))

private theorem edge185 (g : Grid p) : p (-48) < p (-44) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-65) < p (-48) := lt_trans (edge181 g) assumed
  have h2 : p (-65) < p (-82) := g.first (-82) (-65) (-48) (-31) (by decide) h1 (edge124 g)
  have h3 : p (-65) < p (-56) := lt_trans h2 (edge12 g)
  have h4 : p (-47) < p (-56) := g.middle (-65) (-56) (-47) (-38) (by decide) h3 (edge172 g)
  have h5 : p (-73) < p (-56) := lt_trans (edge11 g) h4
  have h6 : p (-73) < p (-90) := g.first (-90) (-73) (-56) (-39) (by decide) h5 (edge8 g)
  have h7 : p (-73) < p (-59) := lt_trans h6 (edge63 g)
  have h8 : p (-45) < p (-59) := g.middle (-73) (-59) (-45) (-31) (by decide) h7 (edge13 g)
  have h9 : p (-66) < p (-59) := lt_trans (edge71 g) h8
  have h10 : p (-63) < p (-48) := lt_trans (edge97 g) assumed
  have h11 : p (-63) < p (-78) := g.first (-78) (-63) (-48) (-33) (by decide) h10 (edge39 g)
  have h12 : p (-97) < p (-78) := lt_trans (edge147 g) h11
  have h13 : p (-59) < p (-78) := g.middle (-97) (-78) (-59) (-40) (by decide) h12 (edge62 g)
  have h14 : p (-59) < p (-52) := lt_trans h13 (edge7 g)
  have h15 : p (-66) < p (-73) := g.first (-73) (-66) (-59) (-52) (by decide) h9 h14
  have h16 : p (-73) < p (-60) := lt_trans h6 (edge14 g)
  have h17 : p (-66) < p (-60) := lt_trans h15 h16
  have h18 : p (-96) < p (-78) := lt_trans (edge1 g) h11
  have h19 : p (-60) < p (-78) := g.middle (-96) (-78) (-60) (-42) (by decide) h18 (edge53 g)
  have h20 : p (-60) < p (-54) := lt_trans h19 (edge54 g)
  have h21 : p (-48) < p (-54) := g.last (-66) (-60) (-54) (-48) (by decide) h17 h20
  have h22 : p (-74) < p (-54) := lt_trans (edge5 g) h21
  have h23 : p (-74) < p (-94) := g.first (-94) (-74) (-54) (-34) (by decide) h22 (edge72 g)
  have h24 : p (-74) < p (-62) := lt_trans h23 (edge82 g)
  have h25 : p (-90) < p (-78) := lt_trans (edge63 g) h13
  have h26 : p (-64) < p (-48) := lt_trans (edge10 g) assumed
  have h27 : p (-64) < p (-80) := g.first (-80) (-64) (-48) (-32) (by decide) h26 (edge3 g)
  have h28 : p (-64) < p (-54) := lt_trans h27 (edge85 g)
  have h29 : p (-44) < p (-34) := lt_trans assumed (edge182 g)
  have h30 : p (-44) < p (-54) := g.middle (-64) (-54) (-44) (-34) (by decide) h28 h29
  have h31 : p (-66) < p (-54) := lt_trans (edge4 g) h30
  have h32 : p (-66) < p (-78) := g.middle (-90) (-78) (-66) (-54) (by decide) h25 h31
  have h33 : p (-66) < p (-51) := lt_trans h32 (edge184 g)
  have h34 : p (-66) < p (-81) := g.first (-81) (-66) (-51) (-36) (by decide) h33 (edge77 g)
  have h35 : p (-102) < p (-81) := lt_trans (edge78 g) h34
  have h36 : p (-60) < p (-81) := g.middle (-102) (-81) (-60) (-39) (by decide) h35 (edge126 g)
  have h37 : p (-60) < p (-55) := lt_trans h36 (edge102 g)
  have h38 : p (-65) < p (-59) := lt_trans (edge2 g) h8
  have h39 : p (-59) < p (-53) := lt_trans h13 (edge180 g)
  have h40 : p (-65) < p (-71) := g.first (-71) (-65) (-59) (-53) (by decide) h38 h39
  have h41 : p (-47) < p (-60) := g.middle (-73) (-60) (-47) (-34) (by decide) h16 (edge178 g)
  have h42 : p (-71) < p (-60) := lt_trans (edge146 g) h41
  have h43 : p (-65) < p (-60) := lt_trans h40 h42
  have h44 : p (-50) < p (-55) := g.last (-65) (-60) (-55) (-50) (by decide) h43 h37
  have h45 : p (-50) < p (-38) := lt_trans h44 (edge9 g)
  have h46 : p (-70) < p (-60) := lt_trans (edge183 g) h41
  have h47 : p (-60) < p (-50) := lt_trans h19 (edge179 g)
  have h48 : p (-40) < p (-50) := g.last (-70) (-60) (-50) (-40) (by decide) h46 h47
  have h49 : p (-62) < p (-50) := lt_trans (edge6 g) h48
  have h50 : p (-62) < p (-74) := g.first (-74) (-62) (-50) (-38) (by decide) h49 h45
  exact lt_asymm h24 h50

private theorem edge186 (g : Grid p) : p (-80) < p (-52) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-24) := g.middle 4 (-24) (-52) (-80) (by decide) (g.cut 4 (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-52) (by decide))

private theorem edge187 (g : Grid p) : p (-70) < p (-48) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-48) < p (-26) := g.middle (-4) (-26) (-48) (-70) (by decide) (g.cut (-4) (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-48) (by decide))

private theorem edge188 (g : Grid p) : p (-55) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-35) < p (-15) := g.middle 5 (-15) (-35) (-55) (by decide) (g.cut 5 (-15) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-15) (-35) (by decide))

private theorem edge189 (g : Grid p) : p (-51) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-35) < p (-19) := g.middle (-3) (-19) (-35) (-51) (by decide) (g.cut (-3) (-19) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-19) (-35) (by decide))

private theorem edge190 (g : Grid p) : p (-46) < p (-39) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-61) < p (-46) := lt_trans (edge158 g) assumed
  have h2 : p (-61) < p (-76) := g.first (-76) (-61) (-46) (-31) (by decide) h1 (edge91 g)
  have h3 : p (-94) < p (-76) := lt_trans (edge38 g) h2
  have h4 : p (-58) < p (-76) := g.middle (-94) (-76) (-58) (-40) (by decide) h3 (edge25 g)
  have h5 : p (-58) < p (-52) := lt_trans h4 (edge19 g)
  have h6 : p (-46) < p (-52) := g.middle (-58) (-52) (-46) (-40) (by decide) h5 (edge174 g)
  have h7 : p (-46) < p (-36) := lt_trans h6 (edge20 g)
  have h8 : p (-56) < p (-46) := lt_trans (edge8 g) assumed
  have h9 : p (-56) < p (-66) := g.first (-66) (-56) (-46) (-36) (by decide) h8 h7
  have h10 : p (-82) < p (-66) := lt_trans (edge12 g) h9
  have h11 : p (-60) < p (-46) := lt_trans (edge126 g) assumed
  have h12 : p (-60) < p (-74) := g.first (-74) (-60) (-46) (-32) (by decide) h11 (edge68 g)
  have h13 : p (-93) < p (-74) := lt_trans (edge81 g) h12
  have h14 : p (-55) < p (-74) := g.middle (-93) (-74) (-55) (-36) (by decide) h13 (edge76 g)
  have h15 : p (-55) < p (-50) := lt_trans h14 (edge79 g)
  have h16 : p (-45) < p (-50) := g.middle (-55) (-50) (-45) (-40) (by decide) h15 (edge67 g)
  have h17 : p (-66) < p (-50) := lt_trans (edge71 g) h16
  have h18 : p (-66) < p (-82) := g.first (-82) (-66) (-50) (-34) (by decide) h17 (edge48 g)
  exact lt_asymm h10 h18

private theorem edge191 (g : Grid p) : p (-75) < p (-51) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-51) < p (-27) := g.middle (-3) (-27) (-51) (-75) (by decide) (g.cut (-3) (-27) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-27) (-51) (by decide))

private theorem edge192 (g : Grid p) : p (-68) < p (-46) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-46) < p (-24) := g.middle (-2) (-24) (-46) (-68) (by decide) (g.cut (-2) (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-46) (by decide))

private theorem edge193 (g : Grid p) : p (-76) < p (-50) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-24) := g.middle 2 (-24) (-50) (-76) (by decide) (g.cut 2 (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-50) (by decide))

private theorem edge194 (g : Grid p) : p (-72) < p (-47) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-47) < p (-22) := g.middle 3 (-22) (-47) (-72) (by decide) (g.cut 3 (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-47) (by decide))

private theorem edge195 (g : Grid p) : p (-45) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-45) := lt_trans (edge106 g) assumed
  have h2 : p (-52) < p (-59) := g.first (-59) (-52) (-45) (-38) (by decide) h1 (edge104 g)
  have h3 : p (-77) < p (-59) := lt_trans (edge151 g) h2
  have h4 : p (-77) < p (-95) := g.first (-95) (-77) (-59) (-41) (by decide) h3 (edge28 g)
  have h5 : p (-77) < p (-62) := lt_trans h4 (edge139 g)
  have h6 : p (-47) < p (-62) := g.middle (-77) (-62) (-47) (-32) (by decide) h5 (edge135 g)
  have h7 : p (-72) < p (-62) := lt_trans (edge194 g) h6
  have h8 : p (-54) < p (-45) := lt_trans (edge51 g) assumed
  have h9 : p (-54) < p (-63) := g.first (-63) (-54) (-45) (-36) (by decide) h8 (edge154 g)
  have h10 : p (-78) < p (-63) := lt_trans (edge54 g) h9
  have h11 : p (-48) < p (-63) := g.middle (-78) (-63) (-48) (-33) (by decide) h10 (edge39 g)
  have h12 : p (-74) < p (-63) := lt_trans (edge5 g) h11
  have h13 : p (-35) < p (-41) := lt_trans assumed (edge58 g)
  have h14 : p (-52) < p (-41) := lt_trans (edge106 g) h13
  have h15 : p (-52) < p (-63) := g.middle (-74) (-63) (-52) (-41) (by decide) h12 h14
  have h16 : p (-52) < p (-42) := lt_trans h15 (edge159 g)
  have h17 : p (-52) < p (-62) := g.middle (-72) (-62) (-52) (-42) (by decide) h7 h16
  have h18 : p (-81) < p (-62) := lt_trans (edge75 g) h17
  have h19 : p (-81) < p (-100) := g.first (-100) (-81) (-62) (-43) (by decide) h18 (edge108 g)
  have h20 : p (-81) < p (-65) := lt_trans h19 (edge74 g)
  have h21 : p (-49) < p (-65) := g.middle (-81) (-65) (-49) (-33) (by decide) h20 (edge103 g)
  have h22 : p (-76) < p (-65) := lt_trans (edge144 g) h21
  have h23 : p (-54) < p (-43) := lt_trans h9 (edge132 g)
  have h24 : p (-54) < p (-65) := g.middle (-76) (-65) (-54) (-43) (by decide) h22 h23
  have h25 : p (-82) < p (-65) := lt_trans (edge149 g) h24
  have h26 : p (-48) < p (-65) := g.middle (-82) (-65) (-48) (-31) (by decide) h25 (edge124 g)
  have h27 : p (-48) < p (-45) := lt_trans h26 (edge2 g)
  have h28 : p (-53) < p (-45) := lt_trans (edge59 g) assumed
  have h29 : p (-53) < p (-61) := g.first (-61) (-53) (-45) (-37) (by decide) h28 (edge141 g)
  have h30 : p (-80) < p (-61) := lt_trans (edge122 g) h29
  have h31 : p (-80) < p (-99) := g.first (-99) (-80) (-61) (-42) (by decide) h30 (edge23 g)
  have h32 : p (-80) < p (-64) := lt_trans h31 (edge45 g)
  have h33 : p (-48) < p (-64) := g.middle (-80) (-64) (-48) (-32) (by decide) h32 (edge3 g)
  have h34 : p (-75) < p (-64) := lt_trans (edge148 g) h33
  have h35 : p (-53) < p (-42) := lt_trans h29 (edge23 g)
  have h36 : p (-53) < p (-64) := g.middle (-75) (-64) (-53) (-42) (by decide) h34 h35
  have h37 : p (-53) < p (-44) := lt_trans h36 (edge10 g)
  have h38 : p (-71) < p (-62) := lt_trans (edge146 g) h6
  have h39 : p (-53) < p (-62) := g.middle (-71) (-62) (-53) (-44) (by decide) h38 h37
  have h40 : p (-82) < p (-62) := lt_trans (edge143 g) h39
  have h41 : p (-82) < p (-102) := g.first (-102) (-82) (-62) (-42) (by decide) h40 (edge84 g)
  have h42 : p (-82) < p (-66) := lt_trans h41 (edge78 g)
  have h43 : p (-50) < p (-66) := g.middle (-82) (-66) (-50) (-34) (by decide) h42 (edge48 g)
  have h44 : p (-50) < p (-46) := lt_trans h43 (edge16 g)
  have h45 : p (-51) < p (-45) := lt_trans (edge189 g) assumed
  have h46 : p (-51) < p (-57) := g.first (-57) (-51) (-45) (-39) (by decide) h45 (edge90 g)
  have h47 : p (-74) < p (-57) := lt_trans (edge18 g) h46
  have h48 : p (-74) < p (-91) := g.first (-91) (-74) (-57) (-40) (by decide) h47 (edge80 g)
  have h49 : p (-74) < p (-60) := lt_trans h48 (edge83 g)
  have h50 : p (-46) < p (-60) := g.middle (-74) (-60) (-46) (-32) (by decide) h49 (edge68 g)
  have h51 : p (-46) < p (-42) := lt_trans h50 (edge53 g)
  have h52 : p (-38) < p (-42) := g.last (-50) (-46) (-42) (-38) (by decide) h44 h51
  have h53 : p (-45) < p (-42) := lt_trans (edge104 g) h52
  have h54 : p (-48) < p (-51) := g.first (-51) (-48) (-45) (-42) (by decide) h27 h53
  have h55 : p (-68) < p (-60) := lt_trans (edge192 g) h50
  have h56 : p (-52) < p (-44) := lt_trans h15 (edge97 g)
  have h57 : p (-52) < p (-60) := g.middle (-68) (-60) (-52) (-44) (by decide) h55 h56
  have h58 : p (-81) < p (-60) := lt_trans (edge75 g) h57
  have h59 : p (-81) < p (-102) := g.first (-102) (-81) (-60) (-39) (by decide) h58 (edge126 g)
  have h60 : p (-81) < p (-66) := lt_trans h59 (edge78 g)
  have h61 : p (-51) < p (-66) := g.middle (-81) (-66) (-51) (-36) (by decide) h60 (edge77 g)
  have h62 : p (-51) < p (-46) := lt_trans h61 (edge16 g)
  have h63 : p (-48) < p (-46) := lt_trans h54 h62
  have h64 : p (-31) < p (-38) := g.last (-52) (-45) (-38) (-31) (by decide) h1 (edge104 g)
  have h65 : p (-44) < p (-38) := lt_trans (edge99 g) h64
  have h66 : p (-44) < p (-42) := lt_trans h65 h52
  have h67 : p (-44) < p (-46) := g.middle (-48) (-46) (-44) (-42) (by decide) h63 h66
  have h68 : p (-75) < p (-57) := lt_trans (edge191 g) h46
  have h69 : p (-75) < p (-93) := g.first (-93) (-75) (-57) (-39) (by decide) h68 (edge162 g)
  have h70 : p (-75) < p (-61) := lt_trans h69 (edge157 g)
  have h71 : p (-47) < p (-61) := g.middle (-75) (-61) (-47) (-33) (by decide) h70 (edge55 g)
  have h72 : p (-72) < p (-61) := lt_trans (edge194 g) h71
  have h73 : p (-35) < p (-39) := lt_trans assumed (edge90 g)
  have h74 : p (-50) < p (-39) := lt_trans (edge0 g) h73
  have h75 : p (-50) < p (-61) := g.middle (-72) (-61) (-50) (-39) (by decide) h72 h74
  have h76 : p (-76) < p (-61) := lt_trans (edge193 g) h75
  have h77 : p (-46) < p (-61) := g.middle (-76) (-61) (-46) (-31) (by decide) h76 (edge91 g)
  have h78 : p (-44) < p (-61) := lt_trans h67 h77
  have h79 : p (-65) < p (-61) := lt_trans (edge181 g) h78
  have h80 : p (-69) < p (-65) := lt_trans (edge152 g) h26
  have h81 : p (-57) < p (-61) := g.last (-69) (-65) (-61) (-57) (by decide) h80 h79
  have h82 : p (-48) < p (-57) := lt_trans h54 h46
  have h83 : p (-70) < p (-57) := lt_trans (edge187 g) h82
  have h84 : p (-44) < p (-57) := g.middle (-70) (-57) (-44) (-31) (by decide) h83 (edge99 g)
  have h85 : p (-53) < p (-57) := lt_trans h37 h84
  have h86 : p (-49) < p (-45) := lt_trans h21 (edge2 g)
  have h87 : p (-49) < p (-53) := g.first (-53) (-49) (-45) (-41) (by decide) h86 (edge58 g)
  have h88 : p (-61) < p (-57) := g.last (-49) (-53) (-57) (-61) (by decide) h87 h85
  exact lt_asymm h81 h88

private theorem edge196 (g : Grid p) : p (-65) < p (-35) :=
  lt_trans (edge2 g) (edge195 g)

private theorem edge197 (g : Grid p) : p (-46) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-54) < p (-46) := lt_trans (edge120 g) assumed
  have h2 : p (-54) < p (-62) := g.first (-62) (-54) (-46) (-38) (by decide) h1 (edge130 g)
  have h3 : p (-81) < p (-62) := lt_trans (edge118 g) h2
  have h4 : p (-81) < p (-100) := g.first (-100) (-81) (-62) (-43) (by decide) h3 (edge108 g)
  have h5 : p (-81) < p (-65) := lt_trans h4 (edge74 g)
  have h6 : p (-49) < p (-65) := g.middle (-81) (-65) (-49) (-33) (by decide) h5 (edge103 g)
  have h7 : p (-49) < p (-45) := lt_trans h6 (edge2 g)
  have h8 : p (-49) < p (-53) := g.first (-53) (-49) (-45) (-41) (by decide) h7 (edge58 g)
  have h9 : p (-71) < p (-53) := lt_trans (edge60 g) h8
  have h10 : p (-71) < p (-89) := g.first (-89) (-71) (-53) (-35) (by decide) h9 (edge59 g)
  have h11 : p (-71) < p (-58) := lt_trans h10 (edge61 g)
  have h12 : p (-45) < p (-58) := g.middle (-71) (-58) (-45) (-32) (by decide) h11 (edge47 g)
  have h13 : p (-82) < p (-62) := lt_trans (edge149 g) h2
  have h14 : p (-82) < p (-102) := g.first (-102) (-82) (-62) (-42) (by decide) h13 (edge84 g)
  have h15 : p (-82) < p (-66) := lt_trans h14 (edge78 g)
  have h16 : p (-50) < p (-66) := g.middle (-82) (-66) (-50) (-34) (by decide) h15 (edge48 g)
  have h17 : p (-50) < p (-46) := lt_trans h16 (edge16 g)
  have h18 : p (-38) < p (-42) := g.last (-50) (-46) (-42) (-38) (by decide) h17 (edge92 g)
  have h19 : p (-38) < p (-34) := g.middle (-30) (-34) (-38) (-42) (by decide) (g.cut (-30) (-34) (by decide)) h18
  have h20 : p (-46) < p (-34) := lt_trans (edge130 g) h19
  have h21 : p (-58) < p (-46) := lt_trans (edge140 g) assumed
  have h22 : p (-58) < p (-70) := g.first (-70) (-58) (-46) (-34) (by decide) h21 h20
  have h23 : p (-58) < p (-45) := lt_trans h22 (edge111 g)
  exact lt_asymm h12 h23

private theorem edge198 (g : Grid p) : p (-46) < p (-35) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-46) := lt_trans (edge0 g) assumed
  have h2 : p (-50) < p (-54) := g.first (-54) (-50) (-46) (-42) (by decide) h1 (edge92 g)
  have h3 : p (-77) < p (-54) := lt_trans (edge107 g) h2
  have h4 : p (-35) < p (-31) := lt_trans assumed (edge91 g)
  have h5 : p (-54) < p (-31) := lt_trans (edge51 g) h4
  have h6 : p (-77) < p (-100) := g.first (-100) (-77) (-54) (-31) (by decide) h3 h5
  have h7 : p (-77) < p (-65) := lt_trans h6 (edge74 g)
  have h8 : p (-35) < p (-41) := lt_trans assumed (edge129 g)
  have h9 : p (-53) < p (-41) := lt_trans (edge59 g) h8
  have h10 : p (-53) < p (-65) := g.middle (-77) (-65) (-53) (-41) (by decide) h7 h9
  have h11 : p (-82) < p (-65) := lt_trans (edge143 g) h10
  have h12 : p (-48) < p (-65) := g.middle (-82) (-65) (-48) (-31) (by decide) h11 (edge124 g)
  have h13 : p (-70) < p (-65) := lt_trans (edge187 g) h12
  have h14 : p (-65) < p (-46) := lt_trans (edge196 g) assumed
  have h15 : p (-51) < p (-46) := lt_trans (edge189 g) assumed
  have h16 : p (-51) < p (-56) := g.first (-56) (-51) (-46) (-41) (by decide) h15 (edge129 g)
  have h17 : p (-74) < p (-56) := lt_trans (edge18 g) h16
  have h18 : p (-74) < p (-92) := g.first (-92) (-74) (-56) (-38) (by decide) h17 (edge73 g)
  have h19 : p (-74) < p (-60) := lt_trans h18 (edge69 g)
  have h20 : p (-46) < p (-60) := g.middle (-74) (-60) (-46) (-32) (by decide) h19 (edge68 g)
  have h21 : p (-65) < p (-60) := lt_trans h14 h20
  have h22 : p (-70) < p (-75) := g.first (-75) (-70) (-65) (-60) (by decide) h13 h21
  have h23 : p (-53) < p (-46) := lt_trans (edge59 g) assumed
  have h24 : p (-53) < p (-60) := g.first (-60) (-53) (-46) (-39) (by decide) h23 (edge190 g)
  have h25 : p (-81) < p (-60) := lt_trans (edge153 g) h24
  have h26 : p (-81) < p (-102) := g.first (-102) (-81) (-60) (-39) (by decide) h25 (edge126 g)
  have h27 : p (-81) < p (-66) := lt_trans h26 (edge78 g)
  have h28 : p (-51) < p (-66) := g.middle (-81) (-66) (-51) (-36) (by decide) h27 (edge77 g)
  have h29 : p (-51) < p (-45) := lt_trans h28 (edge71 g)
  have h30 : p (-51) < p (-57) := g.first (-57) (-51) (-45) (-39) (by decide) h29 (edge90 g)
  have h31 : p (-75) < p (-57) := lt_trans (edge191 g) h30
  have h32 : p (-70) < p (-57) := lt_trans h22 h31
  have h33 : p (-54) < p (-46) := lt_trans (edge51 g) assumed
  have h34 : p (-54) < p (-62) := g.first (-62) (-54) (-46) (-38) (by decide) h33 (edge130 g)
  have h35 : p (-81) < p (-62) := lt_trans (edge118 g) h34
  have h36 : p (-81) < p (-100) := g.first (-100) (-81) (-62) (-43) (by decide) h35 (edge108 g)
  have h37 : p (-81) < p (-65) := lt_trans h36 (edge74 g)
  have h38 : p (-49) < p (-65) := g.middle (-81) (-65) (-49) (-33) (by decide) h37 (edge103 g)
  have h39 : p (-49) < p (-45) := lt_trans h38 (edge2 g)
  have h40 : p (-49) < p (-53) := g.first (-53) (-49) (-45) (-41) (by decide) h39 (edge58 g)
  have h41 : p (-57) < p (-46) := g.last (-24) (-35) (-46) (-57) (by decide) (g.cut (-24) (-35) (by decide)) assumed
  have h42 : p (-52) < p (-46) := lt_trans (edge106 g) assumed
  have h43 : p (-52) < p (-58) := g.first (-58) (-52) (-46) (-40) (by decide) h42 (edge174 g)
  have h44 : p (-76) < p (-58) := lt_trans (edge19 g) h43
  have h45 : p (-76) < p (-94) := g.first (-94) (-76) (-58) (-40) (by decide) h44 (edge25 g)
  have h46 : p (-76) < p (-61) := lt_trans h45 (edge38 g)
  have h47 : p (-46) < p (-61) := g.middle (-76) (-61) (-46) (-31) (by decide) h46 (edge91 g)
  have h48 : p (-57) < p (-61) := lt_trans h41 h47
  have h49 : p (-57) < p (-53) := g.middle (-49) (-53) (-57) (-61) (by decide) h40 h48
  have h50 : p (-55) < p (-46) := lt_trans (edge188 g) assumed
  have h51 : p (-55) < p (-64) := g.first (-64) (-55) (-46) (-37) (by decide) h50 (edge197 g)
  have h52 : p (-80) < p (-64) := lt_trans (edge30 g) h51
  have h53 : p (-48) < p (-64) := g.middle (-80) (-64) (-48) (-32) (by decide) h52 (edge3 g)
  have h54 : p (-75) < p (-64) := lt_trans (edge148 g) h53
  have h55 : p (-35) < p (-42) := lt_trans assumed (edge92 g)
  have h56 : p (-53) < p (-42) := lt_trans (edge59 g) h55
  have h57 : p (-53) < p (-64) := g.middle (-75) (-64) (-53) (-42) (by decide) h54 h56
  have h58 : p (-53) < p (-44) := lt_trans h57 (edge10 g)
  have h59 : p (-57) < p (-44) := lt_trans h49 h58
  have h60 : p (-57) < p (-70) := g.first (-70) (-57) (-44) (-31) (by decide) h59 (edge99 g)
  exact lt_asymm h32 h60

private theorem edge199 (g : Grid p) : p (-98) < p (-64) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-64) < p (-30) := g.middle 4 (-30) (-64) (-98) (by decide) (g.cut 4 (-30) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-30) (-64) (by decide))

private theorem edge200 (g : Grid p) : p (-85) < p (-57) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-57) < p (-29) := g.middle (-1) (-29) (-57) (-85) (by decide) (g.cut (-1) (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-57) (by decide))

private theorem edge201 (g : Grid p) : p (-100) < p (-45) :=
  lt_trans (edge74 g) (edge2 g)

private theorem edge202 (g : Grid p) : p (-69) < p (-46) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-46) < p (-23) := g.middle 0 (-23) (-46) (-69) (by decide) (g.cut 0 (-23) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-23) (-46) (by decide))

private theorem edge203 (g : Grid p) : p (-57) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-37) < p (-17) := g.middle 3 (-17) (-37) (-57) (by decide) (g.cut 3 (-17) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-17) (-37) (by decide))

private theorem edge204 (g : Grid p) : p (-74) < p (-49) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-24) := g.middle 1 (-24) (-49) (-74) (by decide) (g.cut 1 (-24) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-24) (-49) (by decide))

private theorem edge205 (g : Grid p) : p (-45) < p (-34) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-45) := lt_trans (edge27 g) assumed
  have h2 : p (-49) < p (-53) := g.first (-53) (-49) (-45) (-41) (by decide) h1 (edge58 g)
  have h3 : p (-53) < p (-45) := lt_trans (edge15 g) assumed
  have h4 : p (-53) < p (-61) := g.first (-61) (-53) (-45) (-37) (by decide) h3 (edge141 g)
  have h5 : p (-49) < p (-61) := lt_trans h2 h4
  have h6 : p (-76) < p (-61) := lt_trans (edge144 g) h5
  have h7 : p (-46) < p (-61) := g.middle (-76) (-61) (-46) (-31) (by decide) h6 (edge91 g)
  have h8 : p (-46) < p (-42) := lt_trans h7 (edge23 g)
  have h9 : p (-34) < p (-38) := lt_trans assumed (edge104 g)
  have h10 : p (-42) < p (-38) := g.last (-30) (-34) (-38) (-42) (by decide) (g.cut (-30) (-34) (by decide)) h9
  have h11 : p (-46) < p (-50) := g.first (-50) (-46) (-42) (-38) (by decide) h8 h10
  have h12 : p (-66) < p (-50) := lt_trans (edge16 g) h11
  have h13 : p (-66) < p (-82) := g.first (-82) (-66) (-50) (-34) (by decide) h12 (edge48 g)
  have h14 : p (-102) < p (-82) := lt_trans (edge78 g) h13
  have h15 : p (-62) < p (-82) := g.middle (-102) (-82) (-62) (-42) (by decide) h14 (edge84 g)
  have h16 : p (-54) < p (-45) := lt_trans (edge72 g) assumed
  have h17 : p (-71) < p (-53) := lt_trans (edge60 g) h2
  have h18 : p (-71) < p (-89) := g.first (-89) (-71) (-53) (-35) (by decide) h17 (edge59 g)
  have h19 : p (-71) < p (-58) := lt_trans h18 (edge61 g)
  have h20 : p (-45) < p (-58) := g.middle (-71) (-58) (-45) (-32) (by decide) h19 (edge47 g)
  have h21 : p (-54) < p (-58) := lt_trans h16 h20
  have h22 : p (-54) < p (-50) := g.middle (-46) (-50) (-54) (-58) (by decide) h11 h21
  have h23 : p (-74) < p (-53) := lt_trans (edge204 g) h2
  have h24 : p (-34) < p (-32) := lt_trans assumed (edge47 g)
  have h25 : p (-53) < p (-32) := lt_trans (edge15 g) h24
  have h26 : p (-74) < p (-95) := g.first (-95) (-74) (-53) (-32) (by decide) h23 h25
  have h27 : p (-74) < p (-62) := lt_trans h26 (edge139 g)
  have h28 : p (-50) < p (-38) := lt_trans (edge48 g) h9
  have h29 : p (-50) < p (-62) := g.middle (-74) (-62) (-50) (-38) (by decide) h27 h28
  have h30 : p (-54) < p (-62) := lt_trans h22 h29
  have h31 : p (-82) < p (-62) := lt_trans (edge149 g) h30
  exact lt_asymm h15 h31

private theorem edge206 (g : Grid p) : p (-50) < p (-33) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-33) < p (-16) := g.middle 1 (-16) (-33) (-50) (by decide) (g.cut 1 (-16) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-16) (-33) (by decide))

private theorem edge207 (g : Grid p) : p (-83) < p (-56) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-56) < p (-29) := g.middle (-2) (-29) (-56) (-83) (by decide) (g.cut (-2) (-29) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-29) (-56) (by decide))

private theorem edge208 (g : Grid p) : p (-45) < p (-33) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-45) := lt_trans (edge103 g) assumed
  have h2 : p (-37) < p (-41) := g.last (-49) (-45) (-41) (-37) (by decide) h1 (edge58 g)
  have h3 : p (-33) < p (-37) := lt_trans assumed (edge141 g)
  have h4 : p (-41) < p (-37) := g.last (-29) (-33) (-37) (-41) (by decide) (g.cut (-29) (-33) (by decide)) h3
  exact lt_asymm h2 h4

private theorem edge209 (g : Grid p) : p (-84) < p (-56) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-56) < p (-28) := g.middle 0 (-28) (-56) (-84) (by decide) (g.cut 0 (-28) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-28) (-56) (by decide))

private theorem edge210 (g : Grid p) : p (-47) < p (-37) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-56) < p (-47) := lt_trans (edge32 g) assumed
  have h2 : p (-56) < p (-65) := g.first (-65) (-56) (-47) (-38) (by decide) h1 (edge172 g)
  have h3 : p (-56) < p (-45) := lt_trans h2 (edge2 g)
  have h4 : p (-56) < p (-67) := g.first (-67) (-56) (-45) (-34) (by decide) h3 (edge205 g)
  have h5 : p (-84) < p (-67) := lt_trans (edge209 g) h4
  have h6 : p (-50) < p (-67) := g.middle (-84) (-67) (-50) (-33) (by decide) h5 (edge206 g)
  have h7 : p (-77) < p (-67) := lt_trans (edge107 g) h6
  have h8 : p (-57) < p (-47) := lt_trans (edge203 g) assumed
  have h9 : p (-57) < p (-67) := g.middle (-77) (-67) (-57) (-47) (by decide) h7 h8
  have h10 : p (-57) < p (-45) := lt_trans h9 (edge26 g)
  have h11 : p (-57) < p (-69) := g.first (-69) (-57) (-45) (-33) (by decide) h10 (edge208 g)
  have h12 : p (-82) < p (-65) := lt_trans (edge12 g) h2
  have h13 : p (-48) < p (-65) := g.middle (-82) (-65) (-48) (-31) (by decide) h12 (edge124 g)
  have h14 : p (-48) < p (-45) := lt_trans h13 (edge2 g)
  have h15 : p (-37) < p (-42) := lt_trans assumed (edge167 g)
  have h16 : p (-45) < p (-42) := lt_trans (edge141 g) h15
  have h17 : p (-48) < p (-51) := g.first (-51) (-48) (-45) (-42) (by decide) h14 h16
  have h18 : p (-69) < p (-51) := lt_trans (edge152 g) h17
  have h19 : p (-83) < p (-67) := lt_trans (edge207 g) h4
  have h20 : p (-51) < p (-67) := g.middle (-83) (-67) (-51) (-35) (by decide) h19 (edge189 g)
  have h21 : p (-51) < p (-45) := lt_trans h20 (edge26 g)
  have h22 : p (-51) < p (-57) := g.first (-57) (-51) (-45) (-39) (by decide) h21 (edge90 g)
  have h23 : p (-69) < p (-57) := lt_trans h18 h22
  exact lt_asymm h11 h23

private theorem edge211 (g : Grid p) : p (-73) < p (-44) :=
  lt_trans (edge46 g) (edge185 g)

private theorem edge212 (g : Grid p) : p (-90) < p (-58) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-58) < p (-26) := g.middle 6 (-26) (-58) (-90) (by decide) (g.cut 6 (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-58) (by decide))

private theorem edge213 (g : Grid p) : p (-67) < p (-44) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-44) < p (-21) := g.middle 2 (-21) (-44) (-67) (by decide) (g.cut 2 (-21) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-21) (-44) (by decide))

private theorem edge214 (g : Grid p) : p (-74) < p (-44) :=
  lt_trans (edge5 g) (edge185 g)

private theorem edge215 (g : Grid p) : p (-79) < p (-52) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-52) < p (-25) := g.middle 2 (-25) (-52) (-79) (by decide) (g.cut 2 (-25) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-25) (-52) (by decide))

private theorem edge216 (g : Grid p) : p (-49) < p (-44) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-67) < p (-49) := lt_trans (edge213 g) assumed
  have h2 : p (-67) < p (-85) := g.first (-85) (-67) (-49) (-31) (by decide) h1 (edge29 g)
  have h3 : p (-67) < p (-57) := lt_trans h2 (edge200 g)
  have h4 : p (-47) < p (-57) := g.middle (-67) (-57) (-47) (-37) (by decide) h3 (edge210 g)
  have h5 : p (-70) < p (-57) := lt_trans (edge183 g) h4
  have h6 : p (-44) < p (-57) := g.middle (-70) (-57) (-44) (-31) (by decide) h5 (edge99 g)
  have h7 : p (-44) < p (-40) := lt_trans h6 (edge80 g)
  have h8 : p (-36) < p (-40) := g.last (-48) (-44) (-40) (-36) (by decide) (edge185 g) h7
  have h9 : p (-52) < p (-40) := lt_trans (edge20 g) h8
  have h10 : p (-64) < p (-49) := lt_trans (edge10 g) assumed
  have h11 : p (-64) < p (-79) := g.first (-79) (-64) (-49) (-34) (by decide) h10 (edge27 g)
  have h12 : p (-64) < p (-52) := lt_trans h11 (edge215 g)
  have h13 : p (-64) < p (-76) := g.first (-76) (-64) (-52) (-40) (by decide) h12 h9
  have h14 : p (-98) < p (-76) := lt_trans (edge199 g) h13
  have h15 : p (-36) < p (-32) := g.middle (-28) (-32) (-36) (-40) (by decide) (g.cut (-28) (-32) (by decide)) h8
  have h16 : p (-54) < p (-32) := lt_trans (edge110 g) h15
  have h17 : p (-54) < p (-76) := g.middle (-98) (-76) (-54) (-32) (by decide) h14 h16
  have h18 : p (-54) < p (-50) := lt_trans h17 (edge193 g)
  have h19 : p (-66) < p (-49) := lt_trans (edge4 g) assumed
  have h20 : p (-66) < p (-83) := g.first (-83) (-66) (-49) (-32) (by decide) h19 (edge42 g)
  have h21 : p (-66) < p (-55) := lt_trans h20 (edge44 g)
  have h22 : p (-44) < p (-33) := lt_trans assumed (edge103 g)
  have h23 : p (-44) < p (-55) := g.middle (-66) (-55) (-44) (-33) (by decide) h21 h22
  have h24 : p (-73) < p (-55) := lt_trans (edge211 g) h23
  have h25 : p (-73) < p (-91) := g.first (-91) (-73) (-55) (-37) (by decide) h24 (edge56 g)
  have h26 : p (-73) < p (-59) := lt_trans h25 (edge41 g)
  have h27 : p (-45) < p (-59) := g.middle (-73) (-59) (-45) (-31) (by decide) h26 (edge13 g)
  have h28 : p (-99) < p (-79) := lt_trans (edge45 g) h11
  have h29 : p (-59) < p (-79) := g.middle (-99) (-79) (-59) (-39) (by decide) h28 (edge88 g)
  have h30 : p (-45) < p (-79) := lt_trans h27 h29
  have h31 : p (-100) < p (-79) := lt_trans (edge201 g) h30
  have h32 : p (-58) < p (-79) := g.middle (-100) (-79) (-58) (-37) (by decide) h31 (edge140 g)
  have h33 : p (-58) < p (-54) := lt_trans h32 (edge134 g)
  have h34 : p (-58) < p (-62) := g.first (-62) (-58) (-54) (-50) (by decide) h33 h18
  have h35 : p (-74) < p (-55) := lt_trans (edge214 g) h23
  have h36 : p (-74) < p (-93) := g.first (-93) (-74) (-55) (-36) (by decide) h35 (edge76 g)
  have h37 : p (-74) < p (-60) := lt_trans h36 (edge81 g)
  have h38 : p (-46) < p (-60) := g.middle (-74) (-60) (-46) (-32) (by decide) h37 (edge68 g)
  have h39 : p (-69) < p (-60) := lt_trans (edge202 g) h38
  have h40 : p (-98) < p (-79) := lt_trans (edge199 g) h11
  have h41 : p (-60) < p (-79) := g.middle (-98) (-79) (-60) (-41) (by decide) h40 (edge123 g)
  have h42 : p (-60) < p (-51) := lt_trans h41 (edge171 g)
  have h43 : p (-42) < p (-51) := g.last (-69) (-60) (-51) (-42) (by decide) h39 h42
  have h44 : p (-62) < p (-51) := lt_trans (edge84 g) h43
  have h45 : p (-51) < p (-40) := lt_trans (edge77 g) h8
  have h46 : p (-62) < p (-73) := g.first (-73) (-62) (-51) (-40) (by decide) h44 h45
  have h47 : p (-67) < p (-56) := lt_trans h2 (edge49 g)
  have h48 : p (-45) < p (-56) := g.middle (-67) (-56) (-45) (-34) (by decide) h47 (edge205 g)
  have h49 : p (-68) < p (-56) := lt_trans (edge70 g) h48
  have h50 : p (-44) < p (-32) := lt_trans assumed (edge42 g)
  have h51 : p (-44) < p (-56) := g.middle (-68) (-56) (-44) (-32) (by decide) h49 h50
  have h52 : p (-73) < p (-56) := lt_trans (edge211 g) h51
  have h53 : p (-73) < p (-90) := g.first (-90) (-73) (-56) (-39) (by decide) h52 (edge8 g)
  have h54 : p (-73) < p (-58) := lt_trans h53 (edge212 g)
  have h55 : p (-62) < p (-58) := lt_trans h46 h54
  exact lt_asymm h34 h55

private theorem edge217 (g : Grid p) : p (-70) < p (-46) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-46) < p (-22) := g.middle 2 (-22) (-46) (-70) (by decide) (g.cut 2 (-22) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-22) (-46) (by decide))

private theorem edge218 (g : Grid p) : p (-72) < p (-49) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-49) < p (-26) := g.middle (-3) (-26) (-49) (-72) (by decide) (g.cut (-3) (-26) (by decide)) assumed
  exact lt_asymm h1 (g.cut (-26) (-49) (by decide))

private theorem edge219 (g : Grid p) : p (-67) < p (-36) :=
  lt_trans (edge26 g) (edge154 g)

private theorem edge220 (g : Grid p) : p (-49) < p (-36) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-67) < p (-49) := lt_trans (edge219 g) assumed
  have h2 : p (-67) < p (-85) := g.first (-85) (-67) (-49) (-31) (by decide) h1 (edge29 g)
  have h3 : p (-67) < p (-57) := lt_trans h2 (edge200 g)
  have h4 : p (-47) < p (-57) := g.middle (-67) (-57) (-47) (-37) (by decide) h3 (edge210 g)
  have h5 : p (-36) < p (-44) := lt_trans assumed (edge216 g)
  have h6 : p (-57) < p (-44) := lt_trans (edge145 g) h5
  have h7 : p (-57) < p (-70) := g.first (-70) (-57) (-44) (-31) (by decide) h6 (edge99 g)
  have h8 : p (-57) < p (-47) := lt_trans h7 (edge183 g)
  exact lt_asymm h4 h8

private theorem edge221 (g : Grid p) : p (-45) < p (-50) := by
  apply g.flip _ _ (by decide)
  intro assumed
  have h1 : p (-50) < p (-55) := g.first (-55) (-50) (-45) (-40) (by decide) assumed (edge67 g)
  have h2 : p (-75) < p (-55) := lt_trans (edge161 g) h1
  have h3 : p (-75) < p (-95) := g.first (-95) (-75) (-55) (-35) (by decide) h2 (edge188 g)
  have h4 : p (-75) < p (-62) := lt_trans h3 (edge139 g)
  have h5 : p (-49) < p (-62) := g.middle (-75) (-62) (-49) (-36) (by decide) h4 (edge220 g)
  have h6 : p (-73) < p (-62) := lt_trans (edge57 g) h5
  have h7 : p (-35) < p (-40) := g.last (-50) (-45) (-40) (-35) (by decide) assumed (edge67 g)
  have h8 : p (-51) < p (-40) := lt_trans (edge189 g) h7
  have h9 : p (-51) < p (-62) := g.middle (-73) (-62) (-51) (-40) (by decide) h6 h8
  have h10 : p (-51) < p (-43) := lt_trans h9 (edge108 g)
  have h11 : p (-73) < p (-55) := lt_trans (edge31 g) h1
  have h12 : p (-73) < p (-91) := g.first (-91) (-73) (-55) (-37) (by decide) h11 (edge56 g)
  have h13 : p (-73) < p (-59) := lt_trans h12 (edge41 g)
  have h14 : p (-45) < p (-59) := g.middle (-73) (-59) (-45) (-31) (by decide) h13 (edge13 g)
  have h15 : p (-67) < p (-59) := lt_trans (edge26 g) h14
  have h16 : p (-51) < p (-59) := g.middle (-67) (-59) (-51) (-43) (by decide) h15 h10
  have h17 : p (-79) < p (-59) := lt_trans (edge171 g) h16
  have h18 : p (-79) < p (-99) := g.first (-99) (-79) (-59) (-39) (by decide) h17 (edge88 g)
  have h19 : p (-79) < p (-64) := lt_trans h18 (edge45 g)
  have h20 : p (-49) < p (-64) := g.middle (-79) (-64) (-49) (-34) (by decide) h19 (edge27 g)
  have h21 : p (-76) < p (-64) := lt_trans (edge144 g) h20
  have h22 : p (-52) < p (-40) := lt_trans (edge106 g) h7
  have h23 : p (-52) < p (-64) := g.middle (-76) (-64) (-52) (-40) (by decide) h21 h22
  have h24 : p (-52) < p (-42) := lt_trans h23 (edge164 g)
  have h25 : p (-72) < p (-62) := lt_trans (edge218 g) h5
  have h26 : p (-52) < p (-62) := g.middle (-72) (-62) (-52) (-42) (by decide) h25 h24
  have h27 : p (-81) < p (-62) := lt_trans (edge75 g) h26
  have h28 : p (-81) < p (-100) := g.first (-100) (-81) (-62) (-43) (by decide) h27 (edge108 g)
  have h29 : p (-81) < p (-65) := lt_trans h28 (edge74 g)
  have h30 : p (-49) < p (-65) := g.middle (-81) (-65) (-49) (-33) (by decide) h29 (edge103 g)
  have h31 : p (-49) < p (-45) := lt_trans h30 (edge2 g)
  have h32 : p (-37) < p (-41) := g.last (-49) (-45) (-41) (-37) (by decide) h31 (edge58 g)
  have h33 : p (-37) < p (-33) := g.middle (-29) (-33) (-37) (-41) (by decide) (g.cut (-29) (-33) (by decide)) h32
  have h34 : p (-52) < p (-44) := lt_trans h23 (edge10 g)
  have h35 : p (-74) < p (-55) := lt_trans (edge79 g) h1
  have h36 : p (-74) < p (-93) := g.first (-93) (-74) (-55) (-36) (by decide) h35 (edge76 g)
  have h37 : p (-74) < p (-60) := lt_trans h36 (edge81 g)
  have h38 : p (-46) < p (-60) := g.middle (-74) (-60) (-46) (-32) (by decide) h37 (edge68 g)
  have h39 : p (-68) < p (-60) := lt_trans (edge192 g) h38
  have h40 : p (-52) < p (-60) := g.middle (-68) (-60) (-52) (-44) (by decide) h39 h34
  have h41 : p (-81) < p (-60) := lt_trans (edge75 g) h40
  have h42 : p (-81) < p (-102) := g.first (-102) (-81) (-60) (-39) (by decide) h41 (edge126 g)
  have h43 : p (-81) < p (-66) := lt_trans h42 (edge78 g)
  have h44 : p (-51) < p (-66) := g.middle (-81) (-66) (-51) (-36) (by decide) h43 (edge77 g)
  have h45 : p (-51) < p (-45) := lt_trans h44 (edge71 g)
  have h46 : p (-33) < p (-39) := g.last (-51) (-45) (-39) (-33) (by decide) h45 (edge90 g)
  have h47 : p (-37) < p (-39) := lt_trans h33 h46
  have h48 : p (-79) < p (-66) := lt_trans (edge171 g) h44
  have h49 : p (-53) < p (-40) := lt_trans (edge59 g) h7
  have h50 : p (-53) < p (-66) := g.middle (-79) (-66) (-53) (-40) (by decide) h48 h49
  have h51 : p (-82) < p (-66) := lt_trans (edge143 g) h50
  have h52 : p (-50) < p (-66) := g.middle (-82) (-66) (-50) (-34) (by decide) h51 (edge48 g)
  have h53 : p (-50) < p (-46) := lt_trans h52 (edge16 g)
  have h54 : p (-38) < p (-42) := g.last (-50) (-46) (-42) (-38) (by decide) h53 (edge92 g)
  have h55 : p (-45) < p (-42) := lt_trans (edge104 g) h54
  have h56 : p (-51) < p (-46) := lt_trans h44 (edge16 g)
  have h57 : p (-36) < p (-41) := g.last (-51) (-46) (-41) (-36) (by decide) h56 (edge129 g)
  have h58 : p (-53) < p (-41) := lt_trans (edge150 g) h57
  have h59 : p (-80) < p (-60) := lt_trans (edge186 g) h40
  have h60 : p (-80) < p (-100) := g.first (-100) (-80) (-60) (-40) (by decide) h59 (edge22 g)
  have h61 : p (-80) < p (-65) := lt_trans h60 (edge74 g)
  have h62 : p (-50) < p (-65) := g.middle (-80) (-65) (-50) (-35) (by decide) h61 (edge0 g)
  have h63 : p (-77) < p (-65) := lt_trans (edge107 g) h62
  have h64 : p (-53) < p (-65) := g.middle (-77) (-65) (-53) (-41) (by decide) h63 h58
  have h65 : p (-82) < p (-65) := lt_trans (edge143 g) h64
  have h66 : p (-48) < p (-65) := g.middle (-82) (-65) (-48) (-31) (by decide) h65 (edge124 g)
  have h67 : p (-48) < p (-45) := lt_trans h66 (edge2 g)
  have h68 : p (-39) < p (-42) := g.last (-48) (-45) (-42) (-39) (by decide) h67 h55
  have h69 : p (-37) < p (-42) := lt_trans h47 h68
  have h70 : p (-37) < p (-32) := g.middle (-27) (-32) (-37) (-42) (by decide) (g.cut (-27) (-32) (by decide)) h69
  have h71 : p (-78) < p (-65) := lt_trans (edge179 g) h62
  have h72 : p (-52) < p (-39) := lt_trans h40 (edge126 g)
  have h73 : p (-52) < p (-65) := g.middle (-78) (-65) (-52) (-39) (by decide) h71 h72
  have h74 : p (-52) < p (-45) := lt_trans h73 (edge2 g)
  have h75 : p (-31) < p (-38) := g.last (-52) (-45) (-38) (-31) (by decide) h74 (edge104 g)
  have h76 : p (-44) < p (-38) := lt_trans (edge99 g) h75
  have h77 : p (-78) < p (-45) := lt_trans (edge179 g) assumed
  have h78 : p (-78) < p (-59) := lt_trans h77 h14
  have h79 : p (-78) < p (-97) := g.first (-97) (-78) (-59) (-40) (by decide) h78 (edge62 g)
  have h80 : p (-78) < p (-63) := lt_trans h79 (edge147 g)
  have h81 : p (-48) < p (-63) := g.middle (-78) (-63) (-48) (-33) (by decide) h80 (edge39 g)
  have h82 : p (-75) < p (-63) := lt_trans (edge148 g) h81
  have h83 : p (-51) < p (-39) := lt_trans h16 (edge88 g)
  have h84 : p (-51) < p (-63) := g.middle (-75) (-63) (-51) (-39) (by decide) h82 h83
  have h85 : p (-76) < p (-63) := lt_trans (edge116 g) h84
  have h86 : p (-50) < p (-37) := lt_trans assumed (edge141 g)
  have h87 : p (-50) < p (-63) := g.middle (-76) (-63) (-50) (-37) (by decide) h85 h86
  have h88 : p (-50) < p (-44) := lt_trans h87 (edge97 g)
  have h89 : p (-32) < p (-38) := g.last (-50) (-44) (-38) (-32) (by decide) h88 h76
  have h90 : p (-37) < p (-38) := lt_trans h70 h89
  have h91 : p (-38) < p (-34) := g.middle (-30) (-34) (-38) (-42) (by decide) (g.cut (-30) (-34) (by decide)) h54
  have h92 : p (-80) < p (-66) := lt_trans (edge122 g) h50
  have h93 : p (-52) < p (-38) := lt_trans h40 (edge113 g)
  have h94 : p (-52) < p (-66) := g.middle (-80) (-66) (-52) (-38) (by decide) h92 h93
  have h95 : p (-52) < p (-46) := lt_trans h94 (edge16 g)
  have h96 : p (-34) < p (-40) := g.last (-52) (-46) (-40) (-34) (by decide) h95 (edge174 g)
  have h97 : p (-38) < p (-40) := lt_trans h91 h96
  have h98 : p (-36) < p (-31) := g.middle (-26) (-31) (-36) (-41) (by decide) (g.cut (-26) (-31) (by decide)) h57
  have h99 : p (-36) < p (-38) := lt_trans h98 h75
  have h100 : p (-42) < p (-40) := g.last (-36) (-38) (-40) (-42) (by decide) h99 h97
  have h101 : p (-39) < p (-40) := lt_trans h68 h100
  have h102 : p (-39) < p (-38) := g.middle (-37) (-38) (-39) (-40) (by decide) h90 h101
  have h103 : p (-39) < p (-34) := lt_trans h102 h91
  have h104 : p (-48) < p (-51) := g.first (-51) (-48) (-45) (-42) (by decide) h67 h55
  have h105 : p (-48) < p (-46) := lt_trans h104 h56
  have h106 : p (-44) < p (-42) := lt_trans h76 h54
  have h107 : p (-44) < p (-46) := g.middle (-48) (-46) (-44) (-42) (by decide) h105 h106
  have h108 : p (-44) < p (-39) := lt_trans h107 (edge190 g)
  have h109 : p (-34) < p (-39) := g.last (-49) (-44) (-39) (-34) (by decide) (edge216 g) h108
  exact lt_asymm h103 h109

private theorem impossible (g : Grid p) : False := by
  have h1 : p (-68) < p (-50) := lt_trans (edge70 g) (edge221 g)
  have h2 : p (-68) < p (-86) := g.first (-86) (-68) (-50) (-32) (by decide) h1 (edge17 g)
  have h3 : p (-68) < p (-57) := lt_trans h2 (edge163 g)
  have h4 : p (-46) < p (-57) := g.middle (-68) (-57) (-46) (-35) (by decide) h3 (edge198 g)
  have h5 : p (-70) < p (-57) := lt_trans (edge217 g) h4
  have h6 : p (-44) < p (-57) := g.middle (-70) (-57) (-44) (-31) (by decide) h5 (edge99 g)
  have h7 : p (-44) < p (-36) := lt_trans h6 (edge145 g)
  have h8 : p (-65) < p (-50) := lt_trans (edge2 g) (edge221 g)
  have h9 : p (-65) < p (-80) := g.first (-80) (-65) (-50) (-35) (by decide) h8 (edge0 g)
  have h10 : p (-100) < p (-80) := lt_trans (edge74 g) h9
  have h11 : p (-60) < p (-80) := g.middle (-100) (-80) (-60) (-40) (by decide) h10 (edge22 g)
  have h12 : p (-60) < p (-52) := lt_trans h11 (edge186 g)
  have h13 : p (-44) < p (-52) := g.middle (-60) (-52) (-44) (-36) (by decide) h12 h7
  have h14 : p (-64) < p (-52) := lt_trans (edge10 g) h13
  have h15 : p (-44) < p (-40) := lt_trans h6 (edge80 g)
  have h16 : p (-36) < p (-40) := g.last (-48) (-44) (-40) (-36) (by decide) (edge185 g) h15
  have h17 : p (-52) < p (-40) := lt_trans (edge20 g) h16
  have h18 : p (-64) < p (-76) := g.first (-76) (-64) (-52) (-40) (by decide) h14 h17
  have h19 : p (-98) < p (-76) := lt_trans (edge199 g) h18
  have h20 : p (-36) < p (-32) := g.middle (-28) (-32) (-36) (-40) (by decide) (g.cut (-28) (-32) (by decide)) h16
  have h21 : p (-54) < p (-32) := lt_trans (edge110 g) h20
  have h22 : p (-44) < p (-39) := lt_trans h6 (edge162 g)
  have h23 : p (-49) < p (-54) := g.first (-54) (-49) (-44) (-39) (by decide) (edge216 g) h22
  have h24 : p (-76) < p (-54) := lt_trans (edge144 g) h23
  have h25 : p (-76) < p (-98) := g.first (-98) (-76) (-54) (-32) (by decide) h24 h21
  exact lt_asymm h19 h25

end PairGrid

/-- Two local separation thresholds on the integer grid already force a 4-AP. -/
theorem two_band_grid (p : ℤ → ℕ) (inj : Function.Injective p) (free : FourFree p)
    (cuts : ∀ x y, PairGrid.Separated x y → p x < p y) : False :=
  PairGrid.impossible ⟨inj,free,cuts⟩

end Erdos195
