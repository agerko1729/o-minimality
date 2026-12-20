module

public import PeriodGeometricIntegrals.Layout

@[expose] public section

/-!
# Storing a fiber and its pullback along a family of base points
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

variable (x : Pt K)

theorem stored (i : G.Node) (a : Pt (B.R i)) (h : B.projection i a = x) :
    (E i).store a ∈ (layout B S E).bundle.locus i (S.store x) :=
  ⟨(E i).store_mem (show (⊥ : Ideal (B.R i)) ≤ RingHom.ker _ from bot_le),
    (S.pre_store (E i) _ a).trans (congrArg S.store h)⟩

def fiber : (B.bundle.fiber x).Morphism ((layout B S E).bundle.fiber (S.store x)) where
  map i := ⟨fun y => ⟨(E i).store y.val,stored B S E x i _ y.prop⟩,
    ((E i).continuous_store.comp continuous_subtype_val).subtype_mk _⟩
  comm i j _ := ContinuousMap.ext fun y => Subtype.ext ((E i).pre_store (E j) _ y.val).symm

variable {R : Type} [TopologicalSpace R] (f : R → Pt K)

def family : (B.bundle.pull f (B.joint f)).Morphism
    ((layout B S E).bundle.pull (S.store ∘ f) ((layout B S E).joint _)) where
  map i := ⟨fun y => ⟨(y.val.1, (E i).store y.val.2),stored B S E _ i _ y.prop⟩,
    (continuous_subtype_val.fst.prodMk ((E i).continuous_store.comp continuous_subtype_val.snd)).subtype_mk _⟩
  comm i j _ := ContinuousMap.ext fun y =>
    Subtype.ext (Prod.ext rfl ((E i).pre_store (E j) _ y.val.2).symm)

end SharpPeriods.GeometricIntegrals
