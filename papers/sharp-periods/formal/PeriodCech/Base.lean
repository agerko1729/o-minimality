module

public import PeriodCech.Realization

@[expose] public section

/-!
# Embeddings of intersections after continuous change of base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Transport

namespace Family.Realization

variable {S R X : Type} [TopologicalSpace S] [TopologicalSpace R] [TopologicalSpace X] {m : ℕ}
  {B : Bundle S X} {U : Set S} {F : Family B U m} {D : Diagram.Bundle (shape m) S}
  (P : F.Realization D) (p : R → S) (hp : ∀ r, p r ∈ U)

def baseMap (i : Index m) (z : D.space p i) :=
  (z.val.1,P.coord (p z.val.1) (hp _) i ⟨z.val.2,z.2⟩)

/-- Base change of an embedding over the parameter space.
One may repeat the base coordinate and then forget it again. -/
theorem base_emb (h : Continuous p) (i : Index m) : Topology.IsEmbedding (P.baseMap p hp i) := by
  let f : D.space p i → R × (D.node i).total U :=
    fun z => (z.val.1,⟨(p z.val.1,z.val.2),hp _,z.2⟩)
  have h₁ : Continuous (fun z : D.space p i => z.val.1) := continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun z : D.space p i => z.val.2) := continuous_snd.comp continuous_subtype_val
  have hf : Continuous f := h₁.prodMk (((h.comp h₁).prodMk h₂).subtype_mk _)
  let g : R × (D.node i).total U → R × D.X i := fun z => (z.1,z.2.val.2)
  have hg : Continuous g := continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  have he : Topology.IsEmbedding f := Topology.IsEmbedding.of_comp hf hg Topology.IsEmbedding.subtypeVal
  have hl := (Topology.IsEmbedding.id.prodMap (P.graph_emb i)).comp he
  let back : R × X → R × (S × X) := fun z => (z.1,(p z.1,z.2))
  have hb : Continuous back := continuous_fst.prodMk ((h.comp continuous_fst).prodMk continuous_snd)
  have hk : Continuous (P.baseMap p hp i) := h₁.prodMk (continuous_snd.comp (continuous_snd.comp hl.continuous))
  exact Topology.IsEmbedding.of_comp hk hb hl

include P hp in
theorem joint (h : Continuous p) : D.Joint p := by
  intro i j e
  apply (P.base_emb p hp h i).continuous_iff.mpr
  have he : P.baseMap p hp i ∘ D.arrow p i j e = P.baseMap p hp j := by
    funext x
    exact Prod.ext rfl (P.comm _ (hp _) i j e ⟨x.val.2,x.2⟩)
  rw [he]
  exact (P.base_emb p hp h j).continuous

end Family.Realization
end SharpPeriods.Cech
