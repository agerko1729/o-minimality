module

public import PeriodContinuation.Faces
public import PeriodTriangulation.Hardt

@[expose] public section

/-!
# Connected components of semialgebraic sets admit paths
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Cycles Triangulating Cycles.Transport Cycles.Transport.Flags Volumes

open scoped Classical

variable {m d : ℕ} {W : Set (RealSpace m)}

theorem finite_model (h : Signs W d) :
    ∃ k, ∃ D : Set (Face (Fin k)), Nonempty (↥(unionFaces D) ≃ₜ W) := by
  let B := Cycles.Transport.Bundle.mk (fun _ : RealSpace 0 => W) (fun _ => ∅)
  let F : Frame (RealSpace m) m := ⟨ContinuousMap.id _,Topology.IsEmbedding.id⟩
  have hW : F.incidence B.locus = suffix ⁻¹' W := by
    change {z : RealSpace (0+m) | suffix z ∈ id '' W} = _
    rw [image_id]
    rfl
  have hZ : F.incidence B.boundary = ∅ := by
    change {z : RealSpace (0+m) | suffix z ∈ id '' ∅} = _
    rw [image_empty]
    rfl
  let N := m+d
  have hX : Triangulating.Low N 0 (· ∈ F.incidence B.locus) := by
    rw [hW]
    exact Triangulating.Low.of_signs (Cycles.Tests.pull h (Copy.right 0 m)) (Cycles.Size.Fits.start (by omega))
  have hz : Triangulating.Low N 0 (· ∈ F.incidence B.boundary) := by
    rw [hZ]
    exact Triangulating.Low.always False
  have hi : Cycles.Size.Fits N 0 (Fintype.card Empty) := Cycles.Size.Fits.start (by simp)
  let P : Empty → RealSpace 0 → Set (RealSpace m) := Empty.elim
  obtain ⟨_,_,hx⟩ := Triangulating.hardt (F := F) (B := B) (P := P)
    (Cycles.Size.Fits.start (by omega : 0+m ≤ N)) hi hX hz (fun i => i.elim)
  obtain ⟨T⟩ := hx {0} (singleton_nonempty _) (by rintro _ rfl _ rfl; exact fun _ _ => Iff.rfl)
  exact ⟨_,T.product.parts B.locus,⟨T.product.fiber T.product.point⟩⟩

theorem joined_signs (h : Signs W d) {x y : RealSpace m}
    (hx : x ∈ W) (hy : y ∈ connectedComponentIn W x) : JoinedIn W x y := by
  obtain ⟨_,_,⟨e⟩⟩ := finite_model h
  exact component_paths e hx hy


end SharpPeriods.Continuation
