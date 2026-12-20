module

public import PeriodDeligneDimensionBound
public import PeriodCurveAlgebraicity.Primes

@[expose] public section

/-!
# Dimension of the image of an integral scheme
-/

noncomputable section

namespace SharpPeriods.CurveClosures

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {X Y:Space} [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
  (f:X⟶Y)
open DeligneGenericNormalization (field)
open DeligneDimensionOne (scalars)
omit [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left] in
theorem stalk (x:X.left) (y:Y.left) (e:f.left x=y) :
    ∃g:Y.left.presheaf.stalk y ⟶ X.left.presheaf.stalk x,
      Spec.map g≫Y.left.fromSpecStalk y=X.left.fromSpecStalk x≫f.left := by
  subst y
  exact ⟨_,Scheme.SpecMap_stalkMap_fromSpecStalk _⟩

theorem domination (h:DenseRange f.left) : degree Y≤degree X := by
  have a := (genericPoint_spec X.left).image f.left.continuous
  rw [image_univ,h.closure_eq] at a
  obtain ⟨g,p⟩ := stalk f _ _ (a.eq (genericPoint_spec Y.left))
  let _ := scalars X
  let _ := scalars Y
  let t : affine (field X.left) ⟶ affine (field Y.left) := Over.homMk (Spec.map g) (by
    change Spec.map g≫Spec.map (Spec.preimage (_≫Y.hom))=Spec.map (Spec.preimage (_≫X.hom))
    rw [Spec.map_preimage,Spec.map_preimage,←Category.assoc,p,Category.assoc,f.w])
  exact trdeg_le_of_injective (algebraMapOf t) (algebraMapOf t).injective


end SharpPeriods.CurveClosures
