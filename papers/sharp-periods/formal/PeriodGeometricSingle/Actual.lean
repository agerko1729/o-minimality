module

public import PeriodGeometricSingle.Moment
public import PeriodAlgebraicBundleBase.Points
public import PeriodGeometricEvaluation.Actual

@[expose] public section

/-!
# Compatibility with the actual fiber map under algebraic specialization
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricSingle

open AlgebraicBundleDiagram AlgebraicBundleSheet Hyperdescent.Single
open Diagram.System Cycles.Chains
open scoped AffineRings Schemes

open GeometricEvaluation
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] {x : Pt K} {B : Rings ℂ shape}
  (v : AlgebraicBundleBase.Morphism x (rings K R) B)

abbrev place : C(Pt (B.R 0),Schemes.Point (Schemes.fiber (proj K R) (Schemes.specMap x))) :=
  (⟨actual K R x,(actual K R x).continuous⟩ : C(space K R x,_)).comp (v.place.map 0)

theorem inclusion (y : Pt (B.R 0)) :
    Schemes.along (Schemes.inclusion (proj K R) (Schemes.specMap x)) (place v y) =
      Schemes.specMap (y.comp (v.map 0)) :=
  congrArg Subtype.val ((Schemes.fiberHomeo (proj K R) (Schemes.specMap x)).apply_symm_apply
    (homeo K R x (v.place.map 0 y)))

def onCycles (k : ℕ) := (linear K R k x).toLinearMap.comp (v.place.betti k)

theorem representative (k : ℕ) (z : Chain (Pt (B.R 0)) k) (h : IsCycle ∅ k z) :
    Represents _ k (mapping (place v) k z) (onCycles v k (class_ B.space k z h)) := by
  rw [onCycles,LinearMap.comp_apply,natural,← project_eq]
  change Represents _ _ _ (linear K R k x ((system K R x).identify k _))
  rw [linear_apply]
  have he := Hyperdescent.Single.image K R k x (push v.place k z) (pushed v.place k z h)
  change Represents _ k (mapping (place v) k z) _
  unfold place
  rw [mapping_comp]
  exact he

end SharpPeriods.GeometricSingle
