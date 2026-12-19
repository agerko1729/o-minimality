module

public import PeriodCech.Base
public import PeriodCech.Natural

@[expose] public section

/-!
# Endpoint inclusions for the cover of the path pullback
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Transport unitInterval

namespace Family.Realization

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {m : ℕ}
  {B : Bundle S X} {U : Set S} {F : Family B U m} {D : Diagram.Bundle (shape m) S}
  (P : F.Realization D) {s t : S} (γ : Path s t) (hγ : ∀ i, γ i ∈ U)

def pullMap (i : Index m) : C(D.space γ i,B.along γ) :=
  ⟨fun x => ⟨P.baseMap γ hγ i x,(P.on_node (hγ _) i ⟨_,x.2⟩).1⟩,
    (P.base_emb γ hγ γ.continuous i).continuous.subtype_mk _⟩

def pull (h : D.Joint γ) : (F.onPath γ hγ).Atlas (Family.relativePath γ B) (D.pull γ h) where
  map := P.pullMap γ hγ
  embedding i := Topology.IsEmbedding.of_comp (P.pullMap γ hγ i).continuous continuous_subtype_val
    (P.base_emb γ hγ γ.continuous i)
  image i := by
    ext x
    rw [F.intersection_path γ hγ]
    constructor
    · rintro ⟨y,rfl⟩
      exact P.on_node (hγ _) i ⟨_,y.2⟩
    intro h
    rw [← P.image _ (hγ _) i] at h
    obtain ⟨y,he⟩ := h
    exact ⟨⟨(x.val.1,y.val),y.2⟩,Subtype.ext (Prod.ext rfl he)⟩
  comm i j e := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (Prod.ext rfl (P.comm _ (hγ _) i j e ⟨x.val.2,x.2⟩))

theorem endpoint (h : D.Joint γ) (a : I) {u : S} (he : γ a = u) (hu : u ∈ U) :
    (P.fiber hu).Commutes (P.pull γ hγ h) (D.includeAt γ h a he) (B.includeAt γ a he) := by
  subst u
  exact fun _ => rfl

end Family.Realization
end SharpPeriods.Cech
