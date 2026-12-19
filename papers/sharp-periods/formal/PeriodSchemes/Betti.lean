module

public import PeriodSchemes.Family
public import PeriodSchemes.FiberMap

@[expose] public section

/-!
# Ordinary singular homology of the scheme-theoretic fiber pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

variable {X Y : Space} {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (s : Point (affine K)) (f : Y ⟶ X) (E : AffineRings.Affine K)

/-- Complex points of the scheme-theoretic fiber with the image
of the relative fiber. -/
abbrev pairAt := pair (range (along (fiberMap p s f)))

def atSlot := E.store (algebraMapOf s)

def slotHomeo : Point (fiber p s) ≃ₜ (bundle p E f).space (atSlot s E) :=
  (fiberHomeo p s).trans (Homeomorph.setCongr (bundle_locus p E f s).symm)

def pairIso : pairAt p s f ≅ (bundle p E f).fiber (atSlot s E) :=
  ofHomeomorph (slotHomeo p s f E) (fiber_mem p s f)

def bettiIso (k : ℕ) :
    (singular k).obj (pairAt p s f) ≅ (singular k).obj ((bundle p E f).fiber (atSlot s E)) :=
  (singular k).mapIso (pairIso p s f E)

def bettiEquiv (k : ℕ) :
    (singular k).obj (pairAt p s f) ≃ (singular k).obj ((bundle p E f).fiber (atSlot s E)) :=
  ((forget (ModuleCat ℂ)).mapIso (bettiIso p s f E k)).toEquiv
end SharpPeriods.Schemes
