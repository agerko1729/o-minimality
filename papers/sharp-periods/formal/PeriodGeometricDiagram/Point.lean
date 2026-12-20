module

public import PeriodGeometricDiagram.Link
public import PeriodGeometricDiagram.Coordinates

@[expose] public section

/-!
# Cycle comparisons in the complex-point coordinates of the base
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDiagram

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  {B : Rings K G} [Smooth (Schemes.affine K).hom]
  {P : GeometricPeriods.Pair (Schemes.affine K)}
  (L : Link B P.degree P.p P.i (spec K) univ)

open FreeConnection

variable {x y : Schemes.Point (space K)}

omit [Smooth (Schemes.affine K).hom] in
theorem spec_read (s : Schemes.Point (space K)) : spec K (read s) = s := (Schemes.affineHomeo K).apply_symm_apply s

omit [Smooth (Schemes.affine K).hom] in
theorem continuous_read : Continuous (read (A := K)) := (Schemes.affineHomeo K).symm.continuous

def Link.point (s : Schemes.Point (space K)) : cycles B P.degree (read s) ≃ₗ[ℂ] P.cycles s :=
  (L.homology (read s)).trans (GeometricStrata.move P.p P.i P.degree (spec_read s))

theorem Link.travel (γ : Path x y) (b : cycles B P.degree (read x)) (c : cycles B P.degree (read y)) :
    Travel B P.degree (γ.map continuous_read) b c ↔ P.Travels γ (L.point x b) (L.point y c) :=
  (L.travels (γ.map continuous_read) (fun _ => mem_univ _) b c).trans
    (GeometricStrata.travel_congr P.p P.i P.degree _ γ (spec_read x) (spec_read y) (fun t => spec_read (γ t)) _ _)

theorem Link.back (γ : Path x y) (b : P.cycles x) (c : P.cycles y) (h : P.Travels γ b c) :
    Travel B P.degree (γ.map continuous_read) ((L.point x).symm b) ((L.point y).symm c) :=
  (L.travel γ _ _).mpr (by rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply];exact h)

variable [Algebra.Smooth ℂ K] [∀ i,Algebra.Smooth K (B.R i)] (A : AlgebraicBundleCut.Ready B P.degree)

def Link.row (s : Schemes.Point (space K)) : P.cycles s ≃ₗ[ℂ] (Fin A.r → ℂ) :=
  (L.point s).symm.trans (A.row (read s))

end SharpPeriods.GeometricDiagram
