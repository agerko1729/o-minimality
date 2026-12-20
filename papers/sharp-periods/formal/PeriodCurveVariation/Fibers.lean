module

public import PeriodCurvePullbacks

@[expose] public section

/-!
# Degree one on any smooth stable base
-/

noncomputable section

namespace SharpPeriods.CurveVariation

open Set Function CategoryTheory AlgebraicGeometry Schemes
open GeometricPeriods (Pair)
open DeligneGeometry (Mixed)
open DeligneStrata (Structure)
open DeligneSystems (Admissible)
open CurveComparisons (Site curve Detected Spanned)
open CurvePullbacks (W F maximal defect structureOf)
open DeligneCurveDimension (Small)
open scoped Classical Schemes Topology
set_option autoImplicit false

variable {S:Space} [Smooth S.hom] (P:Pair S) [IsSeparated P.p.left]
abbrev first : Pair S := {P with degree:=1}
def site (x:Point S) : Site := by
  have : IsSeparated (fiber P.p x).hom := inferInstanceAs (IsSeparated (Limits.pullback.snd P.p.left x.left))
  have := RelativeBetti.IntegralChains.of_closed (inclusion P.p x)
  have := RelativeBetti.IntegralChains.compact (inclusion P.p x)
  exact CurveComparisons.scheme (fiberMap P.p x P.i)

def Equal := ∀x,defect (site P x)=0
def intrinsic (h:Equal P) : Structure (first P) := fun x => structureOf (site P x) (h x)
def Curves := ∀x:Point S,Small (site P x).X
theorem curves (h:Curves P) : Equal P :=
  fun x => (CurvePullbacks.verified.initial ⟨site P x,h x⟩).choose

theorem known (h:Curves P) (x:Point S) :
    intrinsic P (curves P h) x=(curve 1).mixed ⟨site P x,h x⟩ :=
  (CurvePullbacks.verified.initial ⟨site P x,h x⟩).choose_spec

theorem computes (h:Equal P) (x:Point S) : (intrinsic P h x).W=W (site P x) ∧ (intrinsic P h x).F=F (site P x) := by
  have v := CurvePullbacks.identifies _ (CurvePullbacks.agrees (site P x) (h x)).2
  exact ⟨v.1,v.2.1⟩

theorem interval (h:Equal P) : DeligneSystems.Span (intrinsic P h) 0 3 :=
  ⟨fun x => (congrFun (computes P h x).1 _).trans ((CurvePullbacks.bounds _ _).1 (by decide)),
  fun x => (congrFun (computes P h x).1 _).trans ((CurvePullbacks.bounds _ _).2.1 (by decide))⟩


end SharpPeriods.CurveVariation
