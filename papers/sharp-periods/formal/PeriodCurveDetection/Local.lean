module

public import PeriodCurveDetection.Replacement

@[expose] public section

/-!
# Algebraic representatives subordinate to an affine open cover
-/

noncomputable section

namespace SharpPeriods.CurveDetection

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false
open CurveClosures (Narrow)
open Cycles.Chains

open scoped AffineRings

open DeligneClosedSupports (complex)
theorem factors {U V:Type} [TopologicalSpace U] [TopologicalSpace V] (g:C(U,V))
    (i:Topology.IsInducing g) {n:ℕ}{σ:Simp V n}(t:σ∈within (range g) n) :
    ∃τ:Simp U n,g.comp τ=σ := by
  choose v h using t
  have c : Continuous v := i.continuous_iff.mpr ((show g ∘ v=σ from funext h).symm ▸ σ.continuous)
  exact ⟨⟨v,c⟩,ContinuousMap.ext h⟩

variable (X:Space) [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
def paths : Set (Simp (Point X) 1) := {σ | ∃Z:Closeds X.left,Narrow (X:=X) Z ∧ σ∈within (complex Z) 1}
abbrev coveredBy := supports (paths X) ⊔ (boundary (Point X) 1).range

theorem localizes (C:Chart X) {σ:Simp (Point X) 1}(t:σ∈within (range C.map) 1) : atom σ∈coveredBy X := by
  let f : C(Character C.ring,Point X) := ⟨C.map,C.embedding.continuous⟩
  obtain ⟨v,rfl⟩ := factors f C.embedding.isInducing t
  let E := AffineRings.affine (A:=C.ring)
  obtain ⟨b,q,d,r⟩ := replacement _ (AlgebraicBundleSheet.full E) (atom v)
  rw [←mapping_atom,r,map_add,←boundary_mapping]
  refine (coveredBy X).add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ⟨_,rfl⟩)
  apply supports_push _ q
  intro s h
  exact CurveClosures.path C.enter E h

theorem spans : coveredBy X=⊤ := by
  let B : RelativeBetti.Image.Covering X.left (∅:Set (Point X)) :=
    ⟨fun y => range (Chart.above y).map,fun y => (Chart.above y).embedding.isOpen_range,fun x =>
      ⟨origin x,by rw [Chart.image];exact Chart.above_mem (origin x)⟩⟩
  exact covered B _ le_sup_right (fun i _ w => localizes X (Chart.above i) w)


end SharpPeriods.CurveDetection
