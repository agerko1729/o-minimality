module

public import PeriodCurveDetection.Local

@[expose] public section

/-!
# A single small reduced closed subscheme supports any finite list of paths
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
variable {X:Space}
theorem together {ι:Type*} (G:ι→Closeds X.left) (V:Finset ι) (t:∀i∈V,Narrow (X:=X) (G i)) :
    ∃Z:Closeds X.left,Narrow (X:=X) Z ∧ ∀i∈V,complex (G i)⊆complex Z := by
  have a := fun i (_:i∈V) => (G i).isClosed
  exact ⟨⟨_,isClosed_biUnion_finset a⟩,CurveClosures.finite_union _ V a t,
    fun i s _ b => mem_iUnion₂.mpr ⟨i,s,b⟩⟩

theorem common {c:Chain (Point X) 1} (h:c∈supports (paths X)) :
    ∃Z:Closeds X.left,Narrow (X:=X) Z ∧ c∈supports (within (complex Z) 1) := by
  have v (i:c.support) : ∃Z:Closeds X.left,Narrow (X:=X) Z ∧ i.val∈within (complex Z) 1 := h i.prop
  choose G u t using v
  obtain ⟨Z,a,s⟩ := together G Finset.univ (fun i _ => u i)
  exact ⟨Z,a,fun σ m x => s ⟨σ,m⟩ (Finset.mem_univ _) (t ⟨σ,m⟩ x)⟩

theorem replaces [LocallyOfFiniteType X.hom] [IsSeparated X.hom] (c:Chain (Point X) 1) :
    ∃(Z:Closeds X.left),Narrow (X:=X) Z ∧ ∃b∈supports (within (complex Z) 1),∃u,b+boundary (Point X) 1 u=c := by
  have a : c∈coveredBy X := by rw [spans];trivial
  obtain ⟨b,h,_,⟨u,rfl⟩,s⟩ := Submodule.mem_sup.mp a
  obtain ⟨Z,v,w⟩ := common h
  exact ⟨Z,v,b,w,u,s⟩


end SharpPeriods.CurveDetection
