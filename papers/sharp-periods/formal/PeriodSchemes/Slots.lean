module

public import PeriodSchemes.Continuous
public import PeriodSchemes.Betti

@[expose] public section

/-!
# Using generators of the base coordinate ring as slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Cycles.Transport

variable {X Y : Space} {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (f : Y ⟶ X) (E : AffineRings.Affine K)

theorem continuous_coordinates : Continuous (fun s => atSlot s E) :=
  E.continuous_store.comp (affineHomeo K).continuous_invFun

def encoding : BaseChange (points p f) (bundle p E f) (fun s => atSlot s E) where
  base := continuous_coordinates E
  proj := ContinuousMap.id _
  maps s _ hx := (bundle_locus p E f s).superset hx
  relative _ _ _ := Iff.rfl
  lift := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩
  into z := (bundle_locus p E f _).subset z.2
  after _ := rfl
  unique _ _ _ _ _ h := h

/-- The fiber comparison is unchanged by using affine generators
as parameter coordinates. -/
def geometricPair (s : Point (affine K)) : pairAt p s f ≅ (points p f).fiber s :=
  ofHomeomorph (fiberHomeo p s) (fiber_mem p s f)

theorem pairIso_eq (s : Point (affine K)) :
    pairIso p s f E = (geometricPair p f s).trans ((encoding p f E).iso s) := by
  apply Iso.ext
  apply pair_ext
  ext x
  rfl
end SharpPeriods.Schemes
