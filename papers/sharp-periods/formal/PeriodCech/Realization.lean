module

public import PeriodCech.Placement

@[expose] public section

/-!
# Parameter-dependent chart embeddings on the total loci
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

/-- Embeddings need only be given on the total loci, preserving
the parameter. No map on the chart's Euclidean ambient space
outside the locus is needed. -/
structure Realization (D : Diagram.Bundle (shape m) S) where
  coord : ∀ s ∈ U, ∀ i : Index m, (D.fiber s).X i → X
  embedding : ∀ i : Index m, Topology.IsEmbedding (fun z : (D.node i).total U =>
    (z.val.1,coord z.val.1 z.2.1 i ⟨z.val.2,z.2.2⟩))
  image : ∀ s hs i, range (coord s hs i) = F.locus i s
  comm : ∀ s hs i j (e : (shape m).Edge i j) (x : D.locus j s),
    coord s hs i (D.map i j e s x) = coord s hs j x

variable {F} {D : Diagram.Bundle (shape m) S}

def Placement.realization (P : F.Placement D) : F.Realization D where
  coord _ _ i x := P.map i x.val
  embedding i := (Topology.IsEmbedding.id.prodMap (P.embedding i)).comp Topology.IsEmbedding.subtypeVal
  image s hs i := by
    change range ((P.map i) ∘ (Subtype.val : D.locus i s → _)) = _
    rw [range_comp,Subtype.range_val,P.image _ hs]
  comm := P.comm

namespace Realization

variable (P : F.Realization D) {s : S} (hs : s ∈ U)

def graph (i : Index m) (z : (D.node i).total U) := (z.val.1,P.coord z.val.1 z.2.1 i ⟨z.val.2,z.2.2⟩)

theorem graph_emb (i : Index m) : Topology.IsEmbedding (P.graph i) := P.embedding i

theorem on_node (i : Index m) (x : (D.fiber s).X i) : P.coord s hs i x ∈ F.locus i s := by
  rw [← P.image s hs]
  exact mem_range_self x

theorem fiber_emb (i : Index m) : Topology.IsEmbedding (P.coord s hs i) := by
  let f : (D.fiber s).X i → (D.node i).total U := fun x => ⟨(s,x.val),hs,x.2⟩
  have hf : Continuous f := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have he := Topology.IsEmbedding.of_comp hf (continuous_snd.comp continuous_subtype_val)
    (show Topology.IsEmbedding (fun x : (D.fiber s).X i => x.val) from Topology.IsEmbedding.subtypeVal)
  have h := (P.graph_emb i).comp he
  exact Topology.IsEmbedding.of_comp (continuous_snd.comp h.continuous) (continuous_const.prodMk continuous_id) h

def fiberMap (i : Index m) : C((D.fiber s).X i,B.space s) :=
  ⟨fun x => ⟨P.coord s hs i x,(P.on_node hs i x).1⟩,(P.fiber_emb hs i).continuous.subtype_mk _⟩

def fiber : (F.onFiber hs).Atlas (relative B s) (D.fiber s) where
  map := P.fiberMap hs
  embedding i := (P.fiber_emb hs i).codRestrict _ _
  image i := by
    ext x
    rw [F.intersection_fiber hs,← P.image s hs i]
    exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h⟩,fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩⟩
  comm i j e := ContinuousMap.ext (fun x => Subtype.ext (P.comm s hs i j e x))

end Realization
end Family
end SharpPeriods.Cech
