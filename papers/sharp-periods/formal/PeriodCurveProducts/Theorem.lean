module

public import PeriodCurveProducts.Scheme
public import PeriodCurveProducts.Family

@[expose] public section

/-!
# Intrinsic mixed degree one and both boundary tests for products
-/

noncomputable section

namespace SharpPeriods.CurveProducts

open Set Function CategoryTheory
open PathCocycles (Arc Closed Primitive)
open PathHomology (Returns Cocycle marked)
open Cycles.Transport (pair)
open scoped Classical Topology
set_option autoImplicit false

open Schemes (Point Space)
open AlgebraicGeometry
open GeometricPeriods (Pair)
open CurveComparisons (Site)
open CurvePullbacks (defect)
open CurveVariation (Equal intrinsic family)
open DeligneSystems (Admissible)
open scoped Schemes
structure Claims : Prop where
  topology : ∀{X Y:Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
    {A:Set X} {B:Set Y} (C:Slices A B) (R:Type) [CommRing R],
    PathHomology.push R (px A B≫across C)+PathHomology.push R (py A B≫upward C)=LinearMap.id
  product : ∀(A B:Site) [PathConnectedSpace (Point A.X)] [PathConnectedSpace (Point B.X)],
    Compatible A B → defect A=0 → defect B=0 → PathConnectedSpace (Point (multiply A B).X) ∧ defect (multiply A B)=0
  admissible : ∀{S:Space} [Smooth S.hom] {ι:Type} [Fintype ι] {P:Pair S} {Q:ι→Pair S}
    [IsSeparated P.p.left] [∀i,IsSeparated (Q i).p.left] (f:∀i,CurveVariation.Map P (Q i)),
    Products f → ∀(u:∀i,Equal (Q i)) {r t:ι→ℕ},(∀i,Admissible (family u i) (r i) (t i)) →
      ∃s:Equal P,Admissible (intrinsic P s) 0 3

theorem verified : Claims := ⟨fun C R _ => split_homology C R,@stable,@variation⟩

end SharpPeriods.CurveProducts
