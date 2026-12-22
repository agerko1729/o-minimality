module

public import Speissegger.Frontier
public import Speissegger.Correspondence.Leaf
public import Speissegger.Recovery.SphereReturns

/-!
# Open-cell correspondence in compact analytic spherical families

Each fibre of the prescribed cell can be empty or homeomorphic to
the plane. The presentation of the homeomorphism need not be
definable. Endpoints on any pair of definable gates can be selected
by restricting the resulting relation.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Recovery
namespace Speissegger.Sphere

variable {X : Space → Space} {H : Set Space} {x y : Space}

theorem Travel.ends (h : Travel X H x y) : x ∈ closure H ∧ y ∈ closure H := by
  obtain ⟨t,γ,h,rfl,rfl⟩ := h
  constructor
  · have hlim := (h.deriv _ (left_mem_Icc.mpr h.lt.le)).continuousAt.tendsto
    apply mem_closure_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [Ioo_mem_nhdsGT h.lt] with u hu
    exact h.inside u hu
  have hlim := (h.deriv _ (right_mem_Icc.mpr h.lt.le)).continuousAt.tendsto
  apply mem_closure_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Iio t)))
  filter_upwards [Ioo_mem_nhdsLT h.lt] with u hu
  exact h.inside u hu

/-- The oriented correspondence relation before restriction to specific gates. -/
def cellEdge (X : Space → Space) (H : Set Space) : Set Pair :=
  {p | p.1 ∉ H ∧ p.2 ∉ H ∧ Passage X H p.1 p.2}

theorem edge_iff (hc : ∀ p ∈ globe, ContinuousAt X p) :
    (x,y) ∈ cellEdge X H ↔
      x ∈ closure H \ H ∧ y ∈ closure H \ H ∧ Travel X H x y := by
  constructor
  · rintro ⟨hx,hy,h⟩
    have ht := h.travel (hc _ h.1) (hc _ h.2.1)
    exact ⟨⟨ht.ends.1,hx⟩,⟨ht.ends.2,hy⟩,ht⟩
  exact fun h => ⟨h.1.2,h.2.1.2,h.2.2.passage⟩

variable {A : Type}

def cellEdges (V : A × Space → Space) (B : Set A) (C : Set (A × Space)) : Set (A × Pair) :=
  {p | p.1 ∈ B ∧ p.2 ∈ cellEdge (fun z => V (p.1,z)) (sliceAt C p.1)}

def rim (C : Set (A × Space)) : Set (A × Space) :=
  {p | p.2 ∈ closure (sliceAt C p.1)} ∩ Cᶜ

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Space → Space} {C : Set (A × Space)}

theorem edges_of_preconnected (hc : CompactCoverage (B ×ˢ globe))
    (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hC : Definable sourceAtoms C) (hs : C ⊆ B ×ˢ globe)
    (hr : ∀ a ∈ B, IsPreconnected (closure (sliceAt C a) \ sliceAt C a)) :
    Definable sourceAtoms (cellEdges V B C) := by
  have hw : Definable sourceAtoms (rim C) := hC.slice_closure.inter hC.compl
  have hsub : rim C ⊆ B ×ˢ globe := by
    rintro ⟨a,x⟩ ⟨hh,_⟩
    have hcl : IsClosed {z | (a,z) ∈ B ×ˢ globe} :=
      (hB.isClosed.prod globe_compact.isClosed).preimage (continuous_const.prodMk continuous_id)
    have hs' : sliceAt C a ⊆ {z | (a,z) ∈ B ×ˢ globe} := fun _ he => hs he
    exact closure_minimal hs' hcl hh
  have hd : ∀ a ∈ B, Disjoint (sliceAt C a) (sliceAt (rim C) a) :=
    fun _ _ => Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hf (a : A) (hab : a ∈ B) : ∀ p ∈ globe, ContinuousAt (fun z => V (a,z)) p :=
    fun p hp => ((ha (a,p) ⟨hab,hp⟩).comp (analyticAt_const.prod analyticAt_id)).continuousAt
  have he : cellEdges V B C = returns V (rim C) C := by
    ext ⟨a,x,y⟩
    constructor
    · rintro ⟨hab,h⟩
      exact (edge_iff (hf a hab)).mp h
    intro h
    have hab : a ∈ B := (hsub h.1).1
    exact ⟨hab,(edge_iff (hf a hab)).mpr h⟩
  rw [he]
  exact arbitrary_returns hc hB hb ha ht hw hC hsub hr hd

theorem plane_cells (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hC : Definable sourceAtoms C) (hs : C ⊆ B ×ˢ globe)
    (he : ∀ a ∈ B, sliceAt C a = ∅ ∨ Nonempty (Plane ≃ₜ sliceAt C a)) :
    Definable sourceAtoms (cellEdges V B C) := by
  apply edges_of_preconnected hc hB hb ha ht hC hs
  intro a hab
  rcases he a hab with he | he
  · simpa [he] using (isPreconnected_empty : IsPreconnected (∅ : Set Space))
  have hcp : IsCompact (closure (sliceAt C a)) := globe_compact.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ h => (hs h).2) globe_compact.isClosed)
  exact (Frontier.remainder he.some hcp).2

end Speissegger.Sphere
