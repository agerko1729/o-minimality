module
public import PatchImages
public import PatchSigns
public import PatchRegular
public import PatchGraph
public import CyclicityProof

/-!
# Uniform finiteness for analytic singular line fields

For arbitrary original patches first produce a finite refinement, then
orient separately on each sphere. Only the finitely many signed sums
are submitted to the vector-field theorem.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.AnalyticLines
open Question FamilyQuestion Cyclicity
set_option autoImplicit false

theorem global_finiteness : GlobalFiniteness := by
  intro k K ι L hk
  obtain ⟨m,P,idx,href,hc⟩ := patch_cover L hk
  have signs (a : Param k) (h : a ∈ K) : ∃ s, Coherent (generators P) a s :=
    patches_signs P a (fun x => hc (a,x.val) ⟨h,x.property⟩)
      (patch_agreement L P idx href a h)
  obtain ⟨N,hN⟩ := signed_finiteness (Param k) K m (generators P)
    (fun s => ⟨patches_graph P s, patches_regular P s⟩) signs
  refine ⟨N,fun a h => ?_⟩
  have eq : {C | Isolated L a C} = {C | LineCycle (generators P) a C} :=
    Set.ext (refined_cycle L P idx href a h (fun p hp => hc (a,p) ⟨h,hp⟩))
  rw [eq]
  exact hN a h

end Speissegger.AnalyticLines
