module

public import Speissegger.Correspondence.Graph
public import Speissegger.Correspondence.IntrinsicCells
public import Speissegger.Intrinsic

/-!
# Joint correspondence in graph cells

The complement of the graph gives a connected return set. This
handles the one-dimensional pieces of a cylindrical decomposition
uniformly, even if both the chart and the graph vary.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


lemma Passage.travel_of_agree (h : Passage X H x y) (he : EqOn X Y globe)
    (ha : AnalyticOnNhd ℝ Y globe) : Travel X H x y := by
  have hy := (h.congr he).travel (ha _ h.1).continuousAt (ha _ h.2.1).continuousAt
  exact (hy.first.agree he.symm).travel

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Space → Space} {C : Set (A × Space)}

omit [FiniteDimensional ℝ A] in
lemma Intrinsic.ambient_slice (h : Intrinsic B V) {a : A} (ha : a ∈ B) :
    AnalyticOnNhd ℝ (fun z => extend V (a,z)) globe :=
  fun z hz => (h.extended (a,z) ⟨ha,hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem complement_edges (hB : IsCompact B) (hb : Definable sourceAtoms B) (ha : Intrinsic B V)
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z))) (hC : Definable sourceAtoms C)
    (hc : ∀ a ∈ B, IsPreconnected (globe \ sliceAt C a)) :
    Definable sourceAtoms (cellEdges V B C) := by
  let W := (B ×ˢ globe) ∩ Cᶜ
  have hw : Definable sourceAtoms W := by
    let p := DefMap.var (T := sourceAtoms) (X := A × Space)
    exact ((p.fst.test hb).inter (p.snd.test globe_definable)).inter hC.compl
  have hpre (a) (hab : a ∈ B) : IsPreconnected (sliceAt W a) := by
    have he : sliceAt W a = globe \ sliceAt C a := by
      ext z
      change (a ∈ B ∧ z ∈ globe) ∧ (a,z) ∉ C ↔ z ∈ globe ∧ (a,z) ∉ C
      simp [hab]
    rw [he]
    exact hc a hab
  have hd : ∀ a ∈ B, Disjoint (sliceAt C a) (sliceAt W a) :=
    fun _ _ => Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
  have heq : cellEdges V B C = returns V W C := by
    ext ⟨a,x,y⟩
    constructor
    · rintro ⟨hab,hx,hy,h⟩
      exact ⟨⟨⟨hab,h.1⟩,hx⟩,⟨⟨hab,h.2.1⟩,hy⟩,
        h.travel_of_agree (fun _ hz => (extend_eq V a hz).symm) (ha.ambient_slice hab)⟩
    rintro ⟨hx,hy,h⟩
    exact ⟨hx.1.1,hx.2,hy.2,h.passage⟩
  rw [heq]
  exact intrinsic_returns hB hb ha ht hw hC inter_subset_left hpre hd

theorem graph_edges (hB : IsCompact B) (hb : Definable sourceAtoms B) (ha : Intrinsic B V)
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z))) (hC : Definable sourceAtoms C)
    (hc : ∀ a ∈ B, GraphCell (sliceAt C a)) :
    Definable sourceAtoms (cellEdges V B C) :=
  complement_edges hB hb ha ht hC (fun a ha => (hc a ha).complement)

end Speissegger.Sphere
