module

public import PeriodCech.Diagram
public import PeriodDiagram.Input

@[expose] public section

/-!
# Coordinates for all intersections from coordinates on the single charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport Triangulating

variable {m : ℕ}

theorem chart_exists (i : Index m) : ∃ c : Fin m, c.succ ∈ setAt i := by
  obtain ⟨v,hv,hz⟩ := active i
  obtain ⟨c,rfl⟩ := Fin.exists_succ_eq.mpr hz
  exact ⟨c,hv⟩

theorem node_count (m : ℕ) : (shape m).count ≤ 2^(m+1) := by
  simpa only [shape,Sets,Vertex,Fintype.card_finset,Fintype.card_fin] using Fintype.card_subtype_le (@Active m)

namespace Family

variable {a : ℕ} {X : Type} [TopologicalSpace X]
  {B : Bundle (RealSpace a) X} {U : Set (RealSpace a)} (F : Family B U m)

@[simp] theorem locus_single (c : Fin m) (t : RealSpace a) :
    F.locus (single c) t = B.locus t ∩ F.charts t c := by
  ext x
  simp [locus,vertex]

/-- Supply coordinates only for the original charts. The
distinguished chart on each intersection can be chosen freely. -/
structure Charts where
  dim : Fin m → ℕ
  frame : ∀ c, Frame (F.ambient (single c)) (dim c)
  atNode : Index m → Fin m := fun i => (chart_exists i).choose
  contains : ∀ i, (atNode i).succ ∈ setAt i

namespace Charts

variable {F} (G : F.Charts) (i : Index m)

theorem subset_locus (t : RealSpace a) : F.locus i t ⊆ F.locus (single (G.atNode i)) t := by
  intro x hx
  refine ⟨hx.1,fun v hv => ?_⟩
  simp only [setAt_single,Finset.mem_singleton] at hv
  exact hx.2 v (hv.symm ▸ G.contains i)

theorem subset_ambient : F.ambient i ⊆ F.ambient (single (G.atNode i)) :=
  fun _ ⟨t,ht,hx⟩ => ⟨t,ht,G.subset_locus i t hx⟩

def includeChart : C(F.ambient i,F.ambient (single (G.atNode i))) :=
  ⟨fun x => ⟨x.val,G.subset_ambient i x.2⟩,continuous_subtype_val.subtype_mk _⟩

def coords : Diagram.Coordinates F.diagram where
  dim i := G.dim (G.atNode i)
  frame i := ⟨(G.frame (G.atNode i)).map.comp (G.includeChart i),
    (G.frame _).embedding.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ _)⟩

end Charts

end Family
end SharpPeriods.Cech
