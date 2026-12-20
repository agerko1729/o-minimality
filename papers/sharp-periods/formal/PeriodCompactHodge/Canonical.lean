module

public import PeriodCompactHodge.Strip

@[expose] public section

/-!
# Simultaneous singular cocycles representing all finite-marking lifts
-/

noncomputable section

namespace SharpPeriods.CompactHodge

open Set Function Filter CategoryTheory AlgebraicGeometry PureCup
open Schemes (Space Point along affine)
open DeligneTerms (Pure)
open DeligneCech (points)
open DeligneRational (dual)
open DeligneMarked (Mark mixed)
open DelignePureAbsolute (absolute)
open RelativePotential (Gives)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable (X : Space) [Pure X] {U : Mark X} (t : U.Finite)


attribute [local instance] hausdorff
set_option maxHeartbeats 1200000 in
theorem presented (A : DeligneMarked.Presentation U) (u : dual U 1) (h : u∈(A.mixed 1).F 1) :
    ∃ f,Gives u f := by
  rcases A with ⟨n,i,j,rfl⟩
  have := DelignePairs.smooth i
  change u∈(DelignePairs.mixed i 1).F 1 at h
  rw [(DeligneIntrinsic.identifies i).2] at h
  exact RelativePotential.exists_form i (PureAtlas.structureMap X) (M:=DelignePairs.mark i) rfl u h

theorem has_form (x : H X) : ∃ f,Gives (lift X t x).val f :=
  presented X (DeligneMarked.present t) _ (lift X t x).prop

def cocycle (x : H X) : Raw (points X) 1 := (has_form X finite_empty x).choose
theorem analytic (x : H X) : RelativePotential.Analytic (cocycle X x) := (has_form X finite_empty x).choose_spec.2
theorem closed (x : H X) : diff (cocycle X x)=0 := (has_form X finite_empty x).choose_spec.1.absolute.closed

variable [CompactSpace (Point X)]
theorem gives (x : H X) : Gives (lift X t x).val (cocycle X x) := by
  have : Smooth X.hom := Pure.smooth (X:=X)
  obtain ⟨f,h⟩ := has_form X t x
  have k : f=cocycle X x := RelativePotential.agrees h (has_form X finite_empty x).choose_spec
    ((absolute_lift X t x).trans (absolute_lift X finite_empty x).symm)
  rwa [k] at h

theorem formula (x : H X) : CompactMotion.cls (CompactMotion.points t (closed X x))=(lift X t x).val :=
  (CompactMotion.reads _).unique (gives X t x).1

theorem determines (x : H X) : ∃! f : Raw (points X) 1,∀ (U : Mark X) (t : U.Finite),Gives (lift X t x).val f := by
  have : Smooth X.hom := Pure.smooth (X:=X)
  exact ⟨cocycle X x,fun _ t => gives X t x,fun _ h => RelativePotential.agrees (h ∅ finite_empty) (gives X finite_empty x) rfl⟩

end SharpPeriods.CompactHodge
