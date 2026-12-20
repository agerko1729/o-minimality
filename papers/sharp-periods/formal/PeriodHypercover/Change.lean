module

public import PeriodHypercover.Augment
public import PeriodHypercover.Matching

@[expose] public section

/-!
# Changing the base in a truncated scheme diagram
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Change

variable {N m n : ℕ} {S T : Space} (D : Truncated N) (p : D.X 0 ⟶ S) (u : T ⟶ S)


def Y (n : ℕ) : Space := if h : n ≤ N then pull (D.toBase p h) u else T

def iso (h : n ≤ N) : Y D p u n ≅ pull (D.toBase p h) u :=
  eqToIso (dite_eq_left h)

def first (h : n ≤ N) : Y D p u n ⟶ D.X n :=
  (iso D p u h).hom ≫ pr₁ _ _

def second (h : n ≤ N) : Y D p u n ⟶ T :=
  (iso D p u h).hom ≫ pr₂ _ _

theorem eq' (h : n ≤ N) : first D p u h ≫ D.toBase p h = second D p u h ≫ u := by
  rw [first,second,Category.assoc,Category.assoc,square]

variable {A : Space}

def lift (h : n ≤ N) (x : A ⟶ D.X n) (y : A ⟶ T) (e : x ≫ D.toBase p h = y ≫ u) :
    A ⟶ Y D p u n :=
  Schemes.join _ _ x y e ≫ (iso D p u h).inv

@[simp] theorem lift_first (h : n ≤ N) (x : A ⟶ D.X n) (y : A ⟶ T)
    (e : x ≫ D.toBase p h = y ≫ u) : lift D p u h x y e ≫ first D p u h = x := by
  simp [lift,first]

@[simp] theorem lift_second (h : n ≤ N) (x : A ⟶ D.X n) (y : A ⟶ T)
    (e : x ≫ D.toBase p h = y ≫ u) : lift D p u h x y e ≫ second D p u h = y := by
  simp [lift,second]

theorem ext (h : n ≤ N) {x y : A ⟶ Y D p u n} (e : x ≫ first D p u h = y ≫ first D p u h)
    (f : x ≫ second D p u h = y ≫ second D p u h) : x = y := by
  apply (cancel_mono (iso D p u h).hom).mp
  apply pull_ext (D.toBase p h) u
  · simpa [first] using e
  · simpa [second] using f

def arrow (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) : Y D p u n ⟶ Y D p u m :=
  lift D p u hm (first D p u hn ≫ D.map hm hn f) (second D p u hn)
    (by rw [Category.assoc,D.map_toBase,eq'])

@[simp] theorem arrow_first (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) :
    arrow D p u hm hn f ≫ first D p u hm = first D p u hn ≫ D.map hm hn f :=
  lift_first ..

@[simp] theorem arrow_second (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n) :
    arrow D p u hm hn f ≫ second D p u hm = second D p u hn := lift_second ..

abbrev diagram : Truncated N where
  X := Y D p u
  map := arrow D p u
  id' hn := ext D p u hn (by simp [D.id']) (by simp)
  comp' hl hm hn f g := ext D p u hl (by
    rw [Category.assoc,arrow_first,arrow_first,← Category.assoc,arrow_first,D.comp' hl hm,Category.assoc])
    (by simp)

def projection : Hom (diagram D p u) D where
  app _ h := first D p u h
  natural := arrow_first D p u

end Change

end SharpPeriods.Hypercover
