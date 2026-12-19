module

public import PeriodCech.Gluing

@[expose] public section

/-!
# Open embeddings of charts and the canonical relative family
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Boxes Topology

namespace Gluing

variable {a m : ℕ} (G : Gluing a m)

theorem open_iff (W : Set G.Space) : IsOpen W ↔ ∀ c, IsOpen (G.point c ⁻¹' W) := by
  change IsOpen ((Quotient.mk G.relation) ⁻¹' W) ↔ _
  exact isOpen_sigma_iff

theorem continuous_point (c : Fin m) : Continuous (G.point c) :=
  continuous_def.mpr (fun _ hw => (G.open_iff _).mp hw c)

theorem continuous_projection : Continuous G.projection :=
  continuous_def.mpr (fun _ hw => (G.open_iff _).mpr (fun c => hw.preimage (G.param c).continuous))

theorem point_open (c : Fin m) : IsOpenMap (G.point c) := by
  intro O hO
  apply (G.open_iff _).mpr
  intro d
  let W : Set (G.domain d) := {y | ∃ x, G.same c d x y}
  let f : W → G.domain c := fun y => y.2.choose
  have he : G.point d ⁻¹' (G.point c '' O) = Subtype.val '' (f ⁻¹' O) := by
    ext y
    constructor
    · rintro ⟨x,hx,he⟩
      have hy : y ∈ W := ⟨x,(G.point_eq _ _ _ _).mp he⟩
      have hf : f ⟨y,hy⟩ = x := G.point_inj c (((G.point_eq _ _ _ _).mpr hy.choose_spec).trans he.symm)
      exact ⟨⟨y,hy⟩,show f ⟨y,hy⟩ ∈ O from hf.symm ▸ hx,rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨f u,hu,(G.point_eq _ _ _ _).mpr u.2.choose_spec⟩
  rw [he]
  exact (G.overlaps c d).isOpenMap_subtype_val _ (hO.preimage (G.changes c d))

theorem embedding (c : Fin m) : IsOpenEmbedding (G.point c) :=
  .of_continuous_injective_isOpenMap (G.continuous_point c) (G.point_inj c) (G.point_open c)

def bundle : Bundle (RealSpace a) G.Space :=
  ⟨fun t => {x | G.projection x = t},fun _ => G.part⟩

def family (U : Set (RealSpace a)) : Family G.bundle U m where
  charts _ c := range (G.point c)
  isOpen c := (G.embedding c).isOpen_range.preimage (continuous_snd.comp continuous_subtype_val)
  covers _ _ x _ := G.covers x

end Gluing
end SharpPeriods.Cech
