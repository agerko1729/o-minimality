module

public import PeriodCurveDetection.Finite

@[expose] public section

/-!
# A cycle supported on a closed subscheme comes from its own relative homology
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

open DeligneClosedSupports (complex points)
open DeligneExceptional (pre)
open CurveComparisons (Site)
variable (A:Site) (Z:Closeds A.X.left)

def sub : Site := ⟨source Z,pre (inclusion Z) A.M,A.closed.pull (inclusion Z)⟩
def map : (sub A Z).Map A := ⟨inclusion Z,fun _ t => t⟩
abbrev arrow := DeligneMarked.arrow (map A Z).hom (map A Z).marked
def homology : H (sub A Z).M 1 →ₗ[ℂ] H A.M 1 := ((Cycles.Transport.singular 1).map (arrow A Z)).hom

theorem lift {v:H A.M 1}{c:Chain (Point A.X) 1}
    (h:Represents A.M 1 c v) (s:c∈supports (within (complex Z) 1)) : v∈(homology A Z).range := by
  let f := underlying (arrow A Z)
  have t : Topology.IsEmbedding f := (closed_embedding (inclusion Z)).isEmbedding
  have b : c∈(mapping f 1).range := by
    apply apply_supported LinearMap.id _ s
    intro σ r
    have e : range f=complex Z := points Z
    obtain ⟨τ,rfl⟩ := factors f t.isInducing (e.symm ▸ r)
    exact ⟨_,mapping_atom f τ⟩
  obtain ⟨d,rfl⟩ := b
  have e : IsCycle (sub A Z).M 1 d := by
    have a := h.isCycle
    change boundary _ 0 (mapping f 1 d)∈supports (within A.M 0) at a
    rw [boundary_mapping] at a
    exact reflect_mapping t.injective a
  obtain ⟨w,k⟩ := e.represents
  exact ⟨w,Cycles.Chains.image_injective _ _ ((k.map (arrow A Z)).symm.trans h)⟩


end SharpPeriods.CurveDetection
