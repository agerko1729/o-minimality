module

public import Speissegger.Correspondence.Field
public import Speissegger.Correspondence.Unique
public import Speissegger.Correspondence.Cells
public import Speissegger.Correspondence.Line
public import Speissegger.Analytic

/-!
# Correspondence for intrinsic analytic fields

The two-dimensional statement holds jointly in compact analytic
families. For an individual field the one-dimensional statement
uses only finiteness of the set of accessible endpoints.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


theorem cellEdge_agree (he : EqOn X Y globe) : cellEdge X H = cellEdge Y H := by
  ext p
  exact ⟨fun ⟨hx,hy,h⟩ => ⟨hx,hy,h.congr he⟩,fun ⟨hx,hy,h⟩ => ⟨hx,hy,h.congr he.symm⟩⟩

theorem intrinsic_cells {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {B : Set A} {V : A × Space → Space} {C : Set (A × Space)}
    (hB : IsCompact B) (hb : Definable sourceAtoms B) (ha : Intrinsic B V)
    (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hC : Definable sourceAtoms C) (hs : C ⊆ B ×ˢ globe)
    (he : ∀ a ∈ B, sliceAt C a = ∅ ∨ Nonempty (Plane ≃ₜ sliceAt C a)) :
    Definable sourceAtoms (cellEdges V B C) := by
  have hf (a : A) : EqOn (fun z => V (a,z)) (fun z => extend V (a,z)) globe :=
    fun _ hz => (extend_eq V a hz).symm
  have hEq : cellEdges V B C = cellEdges (extend V) B C := by
    ext ⟨a,p⟩
    unfold cellEdges
    simp only [mem_ofPred_eq,cellEdge_agree (hf a)]
  rw [hEq]
  exact plane_cells (Analytic.compact_coverage (hB.prod globe_compact)) hB hb ha.extended
    (fun a hab => (ht a hab).agree (hf a)) hC hs he

theorem AnalyticField.plane_edge (ha : AnalyticField X)
    (hH : Definable sourceAtoms H) (hs : H ⊆ globe) (e : Plane ≃ₜ H) :
    Definable sourceAtoms (cellEdge X H) := by
  let B : Set ℝ := {0}
  let V := fun z : ℝ × Space => X z.2
  let C := B ×ˢ H
  have he (a : ℝ) (hab : a ∈ B) : sliceAt C a = H := Set.ext fun _ => and_iff_right hab
  have hc : Definable sourceAtoms C := by
    let p := DefMap.var (T := sourceAtoms) (X := ℝ × Space)
    exact (p.fst.test .origin).inter (p.snd.test hH)
  have hd := intrinsic_cells isCompact_singleton Definable.origin (ha.intrinsic B)
    (fun _ _ => ha.1) hc (fun _ h => ⟨h.1,hs h.2⟩)
    (fun a hab => .inr (by rw [he a hab]; exact ⟨e⟩))
  have heq : cellEdge X H = {w | ((0:ℝ),w) ∈ cellEdges V B C} := by
    ext p
    simp [cellEdges,V,B,he 0 rfl]
  rw [heq]
  exact ((DefMap.const (0:ℝ)).pair DefMap.var).test hd

private lemma finite_definable {P : Set Pair} (h : P.Finite) : Definable sourceAtoms P := by
  have : Finite P := h.to_subtype
  have he : P = ⋃ x : P, {w | w - x.val = 0} := by
    ext w
    constructor
    · exact fun hw => mem_iUnion_of_mem ⟨w,hw⟩ (sub_self w)
    intro hw
    obtain ⟨x,hx⟩ := mem_iUnion.mp hw
    exact (sub_eq_zero.mp hx).symm ▸ x.property
  rw [he]
  exact .finite_iUnion fun x => (DefMap.var.sub (DefMap.const x.val)).test .origin

theorem AnalyticField.line_edge (ha : AnalyticField X) (e : ℝ ≃ₜ H) :
    Definable sourceAtoms (cellEdge X H) := by
  obtain ⟨Y,he,hY⟩ := ha.extension
  rw [cellEdge_agree he]
  have hf := Frontier.accessible_finite e
  apply finite_definable
  apply (hf.prod hf).subset
  rintro ⟨x,y⟩ ⟨hx,hy,h⟩
  obtain ⟨t,γ,hg,rfl,rfl⟩ := h.travel (hY _ h.1).continuousAt (hY _ h.2.1).continuousAt
  exact Frontier.endpoints hg.lt (fun r hr => (hg.deriv r hr).continuousAt) hg.inside hx hy

def Cell (H : Set Space) : Prop :=
  H ⊆ globe ∧ Definable sourceAtoms H ∧ (Nonempty (Plane ≃ₜ H) ∨ Nonempty (ℝ ≃ₜ H))

theorem AnalyticField.cell (ha : AnalyticField X) (h : Cell H) :
    Definable sourceAtoms (cellEdge X H) := by
  rcases h with ⟨hs,hd,e | e⟩
  · exact ha.plane_edge hd hs e.some
  exact ha.line_edge e.some

end Speissegger.Sphere
