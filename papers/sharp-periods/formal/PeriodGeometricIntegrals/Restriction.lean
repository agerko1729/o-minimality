module

public import PeriodGeometricIntegrals.Sections
public import PeriodGeometricScalar

@[expose] public section

/-!
# Pulling an arbitrary regular algebraic section back to the diagram model
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricStrata AlgebraicBundle
open AlgebraicBundleSheet RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry AffineRings
variable {Y : Schemes.Space} [Smooth Y.hom] {P : Pair Y} (D : Image P)
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] [IsDomain K]
  [Smooth (Schemes.affine K).hom] (j : Schemes.affine K ⟶ Y)
  (h : Supports P.p P.i (range j.left)) (B : GeometricDirect.Basis P.p P.i P.degree j)
variable {U : Y.left.Opens} (a : Γ(D.M,U))

open GeometricDiagram
variable (hD : GeometricComparison.regular D) (hj : ⊤ ≤ j.left ⁻¹ᵁ U)

set_option maxHeartbeats 900000 in
include h hD hj in
theorem class_on_model :
    ∃ w : B.ring.H P.degree, ∀ (x : Pt K) (b : cycles B.ring P.degree x),
      B.deRham.value x w b = D.period a (points j x) (B.betti.homology x b) := by
  let g : GeometricDirect.GaussManin := GeometricDirect.gaussManin
  let E := GeometricComparison.image P j h B g
  let C := GeometricComparison.compatible P j h
  have hE := IntegralTraits.rational _ (GeometricComparison.arithmetic P j h B g)
  obtain ⟨t,ht,_⟩ := AlgebraicBundleRestriction.periods C D E hE hD hj a
  obtain ⟨w,hw⟩ := sections B.ring P.degree B.deRham t
  refine ⟨w,fun x => ?_⟩
  obtain ⟨s,rfl⟩ := (Schemes.affineHomeo K).symm.surjective x
  change ∀ (b : cycles B.ring P.degree (FreeConnection.read s)), _
  intro b
  let L := GeometricComparison.chartLink P j h B
  have eq := L.period B.deRham _ (g B.deRham).2 w s (L.point s b)
  have he := eq.trans (congrArg (B.deRham.value _ w) ((L.point s).symm_apply_apply b))
  have ha := ht s trivial (L.point s b)
  change FreeConnection.section_ (GeometricDiagram.section_ B.deRham w) = t at hw
  refine he.symm.trans ((congrArg (fun u => E.period u s (L.point s b)) hw).trans (ha.trans ?_))
  let c := fun y z => D.period a _ (lin P.p P.i P.degree j y z)
  refine (moved c (spec_read s) (B.betti.change.homology _ b)).trans ?_
  exact congrArg (D.period a _) ((lin P.p P.i P.degree j _).apply_symm_apply _)

end SharpPeriods.GeometricIntegrals
