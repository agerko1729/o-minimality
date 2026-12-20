module

public import PeriodCurvePullbacks.Existence

@[expose] public section

/-!
# Maximal extension of the curve theory in degree one
-/

noncomputable section

namespace SharpPeriods.CurvePullbacks

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveComparisons (Site curve Agrees Sends)
open DeligneClosedSupports (complex)
open MixedSubobjects (ofMixed)
open CurveClosures (Narrow)
open CurveDetection (sub map)
open DeligneGeometry (Mixed)

open CurveComparisons (Theory Extends)
def maximal : Theory 1 where
  objects := {A | defect A=0}
  mixed A := structureOf _ A.prop
  effective A := (CurveComparisons.from_tests (CurveDetection.detected A.val) (agrees _ A.prop).2).2.1
  graded A := (CurveComparisons.from_tests (CurveDetection.detected A.val) (agrees _ A.prop).2).2.2.1
  maps f := CurveComparisons.tests f (CurveDetection.detected _) (agrees _ _).2 (agrees _ _).2

theorem largest (T:Theory 1) (p:Extends (curve 1) T) : Extends T maximal := by
  intro A
  obtain ⟨h,w⟩ := (identifies A.val (CurveComparisons.compared p A.prop).2).2.2
  exact ⟨h,w.symm⟩

structure Claims : Prop where
  monotone : ∀A,Monotone (W A) ∧ Antitone (F A) ∧ ∀k,RationalHodge.Rational (A.L 1) (W A k)
  limits : ∀A k,(k<0 → W A k=⊥) ∧ (2≤k → W A k=⊤) ∧ (k≤0 → F A k=⊤) ∧ (2≤k → F A k=⊥)
  functorial : ∀{A B:Site}(f:A.Map B) b k,flag B b k≤(flag A b k).comap (f.betti 1)
  closed : ∀A:Site,∃Z:Closeds A.X.left,∃h:Small (source Z),Complete A (test A Z h) ∧ Injective ((map A Z).betti 1)
  numerical : ∀A,0≤defect A ∧ ((∃!Z,Agrees (curve 1) A Z) ↔ defect A=0)
  identifies : ∀(A:Site)(Z:A.Data 1),Sends (curve 1) A Z → Z.W=W A ∧ Z.F=F A ∧ ∃h:defect A=0,Z=structureOf A h
  initial : Extends (curve 1) maximal
  maximality : ∀T,Extends (curve 1) T → Extends T maximal

theorem verified : Claims :=
  ⟨filtered,bounds,@natural,fun A => by
    obtain ⟨Z,h,a⟩ := decisive A
    exact ⟨Z,h,a,complete_injective A (f:=test A Z h) a⟩,criterion,fun A _ => identifies A,
    largest (curve 1) (fun a => ⟨a.prop,rfl⟩),largest⟩


end SharpPeriods.CurvePullbacks
