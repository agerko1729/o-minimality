module

public import PeriodCech.Presentation

@[expose] public section

/-!
# Characterization by chart integrals on ordinary relative classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes

namespace Presentation

variable {a b N j m r : ℕ} {X : Type} [TopologicalSpace X] (G : Presentation a X N j)
  {t : RealSpace a} (ht : t ∈ G.used)

/-- This criterion uses actual Bochner integrals on the node
simplices. It is independent of the choice of a lift of the
ordinary class to the diagram. -/
def Evaluates (v : (singular G.dimension).obj (G.bundle.fiber t) → ℂ) :=
  ∀ x : (G.diagram.fiber t).cycles G.dimension, G.base.coords.Tame t x.val →
    v ((G.realization.fiber ht).compareCycle G.dimension x) =
      (G.forms.ambient.cochain t).total G.dimension x.val

theorem ordinary_evaluates : G.Evaluates ht (G.pairing.value t) := by
  intro x hx
  exact (G.values.agrees ht ((G.diagram.fiber t).project G.dimension x)).trans (G.evaluates ht x hx)

theorem representative (v : (singular G.dimension).obj (G.bundle.fiber t)) :
    ∃ x : (G.diagram.fiber t).cycles G.dimension, G.base.coords.Tame t x.val ∧
      (G.realization.fiber ht).compareCycle G.dimension x = v := by
  have hv := G.valid ht
  let T := G.realization.fiber ht
  obtain ⟨x,hx,he⟩ := (G.base.maps.support hv).lift_class (G.base.cancel t hv)
    (G.base.shift t hv).some ((T.equiv G.dimension).symm v)
  refine ⟨x,(G.base.maps.all_iff hv _).mp hx,?_⟩
  rw [← T.equiv_project,he]
  exact (T.equiv G.dimension).apply_symm_apply v

theorem unique_ordinary :
    ∃! v : (singular G.dimension).obj (G.bundle.fiber t) →ₗ[ℂ] ℂ, G.Evaluates ht v := by
  refine ⟨G.pairing.value t,G.ordinary_evaluates ht,fun f hf => LinearMap.ext (fun v => ?_)⟩
  obtain ⟨x,hx,rfl⟩ := G.representative ht v
  exact (hf x hx).trans (G.ordinary_evaluates ht x hx).symm

theorem given {Z : Branch b a m N r} (P : Presentation a Z.Space N j)
    (he : Z.pairing = P.pairing) (hu : ∀ y ∈ Z.domain, suffix y ∈ P.used) : Given j Z :=
  ⟨P.values,he,hu,P.input,fun _ h => P.computes h⟩

end Presentation
end SharpPeriods.Cech
