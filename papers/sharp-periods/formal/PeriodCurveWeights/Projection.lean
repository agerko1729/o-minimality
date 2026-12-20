module

public import PeriodCurveProducts.Scheme

@[expose] public section

/-!
# Splitting modulo the kernel of forgetful pullback for disconnected markings
-/

noncomputable section

namespace SharpPeriods.CurveWeights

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
open CurvePullbacks (Test step flag W F defect maximal arrow mixed)
open DeligneClosedSupports (Algebraic)

open Cycles.Transport (pair)
open DeligneExcision (move)
open RelativeBetti (Cohomology pull)
open CurveProducts (px py Slices)
variable {X Y:Type} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X] [PathConnectedSpace Y]
  (A:Set X) (B:Set Y) (x:A) (y:B)
abbrev marks := A×ˢB
abbrev clearMarks := (∅:Set X)×ˢ(∅:Set Y)
def changeMarks : pair (clearMarks (X:=X) (Y:=Y)) ⟶ pair (marks A B) := move (ContinuousMap.id _) (fun _ h => h.1.elim)
def anchor : Slices (∅:Set X) (∅:Set Y) := ⟨x,y,by simp,by simp,by simp⟩
def sliceX : pair A⟶pair (marks A B) := move (anchor A B x y).first (fun _ h => ⟨h,y.prop⟩)
def sliceY : pair B⟶pair (marks A B) := move (anchor A B x y).second (fun _ h => ⟨x.prop,h⟩)

theorem projection (v:Cohomology (pair (marks A B)) 1) :
    pull 1 (changeMarks A B) (pull 1 (px A B) (pull 1 (sliceX A B x y) v)+
      pull 1 (py A B) (pull 1 (sliceY A B x y) v))=pull 1 (changeMarks A B) v := by
  let h := changeMarks A B
  let c := anchor A B x y
  have a : h≫px A B≫sliceX A B x y=px ∅ ∅≫CurveProducts.across c≫h := by
    apply Cycles.Transport.pair_ext;ext z;rfl
  have b : h≫py A B≫sliceY A B x y=py ∅ ∅≫CurveProducts.upward c≫h := by
    apply Cycles.Transport.pair_ext;ext z;rfl
  have u := congrArg (fun f => pull 1 f v) a
  have t := congrArg (fun f => pull 1 f v) b
  simp only [DeligneExceptional.pull_comp,LinearMap.comp_apply] at u t
  rw [map_add,u,t]
  exact CurveProducts.splits c _


end SharpPeriods.CurveWeights
