module

public import PeriodCech.Family
public import PeriodCech.Cancel

@[expose] public section

/-!
# Families of chart embeddings and their jointly continuous arrows
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open Transport

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {m : ℕ}
  {B : Bundle S X} {U : Set S} (F : Family B U m)

/-- Embeddings of independently presented chart intersections
in a common ambient topological space. -/
structure Placement (D : Diagram.Bundle (shape m) S) where
  map : ∀ i : Index m, C(D.X i,X)
  embedding : ∀ i, Topology.IsEmbedding (map i)
  image : ∀ s ∈ U, ∀ i, map i '' D.locus i s = F.locus i s
  comm : ∀ s ∈ U, ∀ i j (e : (shape m).Edge i j) (x : D.locus j s),
    map i (D.map i j e s x).val = map j x.val

namespace Placement

variable {F} {D : Diagram.Bundle (shape m) S} (P : F.Placement D) {s : S} (hs : s ∈ U)

include hs in
theorem on_node (i : Index m) {x : D.X i} (hx : x ∈ D.locus i s) : P.map i x ∈ F.locus i s := by
  rw [← P.image s hs i]
  exact ⟨_,hx,rfl⟩

def fiberMap (i : Index m) : C((D.fiber s).X i,B.space s) :=
  ⟨fun x => ⟨P.map i x.val,(P.on_node hs i x.2).1⟩,
    ((P.map i).continuous.comp continuous_subtype_val).subtype_mk _⟩

def fiber : (F.onFiber hs).Atlas (relative B s) (D.fiber s) where
  map := P.fiberMap hs
  embedding i := ((P.embedding i).comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
  image i := by
    ext x
    rw [F.intersection_fiber hs]
    constructor
    · rintro ⟨y,rfl⟩
      exact P.on_node hs i y.2
    intro h
    obtain ⟨y,hy,he⟩ := (P.image s hs i).symm ▸ h
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  comm i j e := ContinuousMap.ext (fun x => Subtype.ext (P.comm s hs i j e x))

variable {R : Type} [TopologicalSpace R] (p : R → S) (hp : ∀ r, p r ∈ U)

include P hp in
/-- For intersection arrows joint continuity follows directly
from the embeddings. The change of base need not be continuous. -/
theorem joint : D.Joint p := by
  intro i j e
  let g : D.space p i → R × X := Prod.map id (P.map i) ∘ Subtype.val
  have hg : Topology.IsEmbedding g :=
    (Topology.IsEmbedding.id.prodMap (P.embedding i)).comp Topology.IsEmbedding.subtypeVal
  apply hg.continuous_iff.mpr
  have he : g ∘ D.arrow p i j e = Prod.map id (P.map j) ∘ Subtype.val := by
    funext x
    exact Prod.ext rfl (P.comm _ (hp _) i j e ⟨x.val.2,x.2⟩)
  rw [he]
  exact (continuous_id.prodMap (P.map j).continuous).comp continuous_subtype_val

end Placement

end Family
end SharpPeriods.Cech
