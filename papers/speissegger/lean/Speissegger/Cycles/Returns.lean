module

public import Speissegger.Cycles.Chart
public import Speissegger.Cycles.Loops

@[expose] public section

/-! # Fixed points of finitely many first-return maps -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane} {B : Set A} {O : Set Plane} {W H : Set (A × Plane)}
  {X : Plane → Plane} {x y z : Plane} {a : A}

theorem bounded_matching {D : Set Plane} {γ η : ℝ → Plane} {T : ℝ} (M : Gauge)
    (h : Segment X D η 0 T) (hc : ContinuousOn γ I) : ∃ e, Close M γ η 0 1 0 T e :=
  ⟨_,(measured_distance hc h).mpr (lt_add_one _)⟩

theorem mark_iff_first_arcs {D : Set Plane} {γ : ℝ → Plane} (M : Gauge) (hc : ContinuousOn γ I) :
    Marked X D x y z ↔ (∃ e, Part M γ X D x y z e) ∨ (z = x ∧ ∃ e, Part M γ X D x y y e) := by
  constructor
  · rintro ⟨T,η,h,h₀,h₁,q,hq,he⟩
    rcases hq.1.eq_or_lt with rfl | hl
    · obtain ⟨e,hn⟩ := bounded_matching M h hc
      exact .inr ⟨he.symm.trans h₀,e,T,η,h,h₀,h₁,T,⟨h.lt,le_rfl⟩,h₁,hn⟩
    obtain ⟨e,hn⟩ := bounded_matching M (h.restrict le_rfl hl hq.2) hc
    exact .inl ⟨e,T,η,h,h₀,h₁,q,⟨hl,hq.2⟩,he,hn⟩
  rintro (⟨e,T,η,h,h₀,h₁,q,hq,he,_⟩ | ⟨he,e,T,η,h,h₀,h₁,_⟩)
  · exact ⟨T,η,h,h₀,h₁,q,Ioc_subset_Icc_self hq,he⟩
  exact ⟨T,η,h,h₀,h₁,0,left_mem_Icc.mpr h.lt.le,h₀.trans he.symm⟩

def periodicWithin (X : Plane → Plane) (O : Set Plane) (x y : Plane) :=
  ∃ C, IsPeriodicOrbit X C ∧ C ⊆ O ∧ x ∈ C ∧ y ∈ C

def pairs (V : A × Plane → Plane) (B : Set A) (O : Set Plane) : Set (A × Ends) :=
  {w | w.1 ∈ B ∧ periodicWithin (field V w.1) O w.2.1 w.2.2}

theorem pairs_iff (h : ∀ a ∈ B, Represents (field V a) O) {g : A → ℝ → Plane}
    (M : Gauge) (hc : ∀ a ∈ B, ContinuousOn (g a) I) :
    (a,x,y) ∈ pairs V B O ↔ ∃ e, ((a,x,y),e) ∈ loopArcs M V B O g ∅ := by
  constructor
  · rintro ⟨ha,C,hC,hs,hx,hy⟩
    obtain ⟨T,η,h,he⟩ := h a ha C hC hs x hx
    have hp : ∃ q ∈ Ioc 0 T, η q = y := by
      obtain ⟨q,hq,he'⟩ := he.symm ▸ hy
      rcases hq.1.eq_or_lt with rfl | hl
      · exact ⟨T,⟨h.seg.lt,le_rfl⟩,h.stop.trans (h.start.symm.trans he')⟩
      exact ⟨q,⟨hl,hq.2⟩,he'⟩
    obtain ⟨q,hq,he'⟩ := hp
    obtain ⟨e,hm⟩ := bounded_matching M (h.seg.restrict le_rfl hq.1 hq.2) (hc a ha)
    exact ⟨e,loopArcs_iff.mpr ⟨ha,T,η,h,fun _ _ h => h,q,hq,he',hm⟩⟩
  rintro ⟨e,he⟩
  obtain ⟨ha,T,η,h,_,q,hq,hy,_⟩ := loopArcs_iff.mp he
  exact ⟨ha,_,h.orbit,h.maps.image_subset,h.starts,q,Ioc_subset_Icc_self hq,hy⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem Access.marks (h : Access V B O)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : W ⊆ B ×ˢ O) (ht : ∀ a ∈ B, sliceAt H a ⊆ O)
    (hc : ∀ a ∈ B, IsPreconnected (sliceAt W a)) (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (markedReturns V W H) := by
  let c := fun _ : ℝ => (0:Plane)
  have h₀ : DefMap sourceAtoms I c := (DefMap.const (0:Plane)).restrict (def_interval DefMap.var) (subset_univ _)
  have hg := reference_const h.rules.base h₀ continuousOn_const
  have hm := (h.initial Gauge.standard hg hw hh hs ht hc hd).ex
  let w := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  have hk := (def_eq w.snd w.fst.snd.fst).inter ((w.fst.pair w.fst.snd.snd).test hm)
  convert hm.union hk using 1
  apply Set.ext
  rintro ⟨⟨a,x,y⟩,z⟩
  change ((a,x) ∈ W ∧ (a,y) ∈ W ∧ Marked _ _ _ _ _) ↔ _
  rw [mark_iff_first_arcs Gauge.standard (γ := c) continuousOn_const]
  constructor
  · rintro ⟨hx,hy,⟨e,he⟩ | ⟨he,e,h⟩⟩
    · exact .inl ⟨e,hx,hy,he⟩
    exact .inr ⟨he,e,hx,hy,h⟩
  rintro (⟨e,hx,hy,h⟩ | ⟨he,e,hx,hy,h⟩)
  · exact ⟨hx,hy,.inl ⟨e,h⟩⟩
  exact ⟨hx,hy,.inr ⟨he,e,h⟩⟩

namespace Sections
variable (K : Sections V B O) (i : Fin K.count)

def insideArc := (Prod.snd ⁻¹' O) \ K.W i

def graph := returns V (K.W i) (K.insideArc i)
def marks := markedReturns V (K.W i) (K.insideArc i)

theorem named_marks (h : Access V B O) : Definable sourceAtoms (K.marks i) := by
  have hs := (DefMap.var (T := sourceAtoms) (X := A × Plane)).snd.test h.rules.phase
  exact h.marks (K.named i) (hs.inter (K.named i).compl) (K.inside i) (fun _ _ => sdiff_subset)
    (fun a ha => (K.transverse i a ha).connected) (fun _ _ => Set.disjoint_left.mpr fun _ hz => hz.2)

theorem named_graph (h : Access V B O) : Definable sourceAtoms (K.graph i) :=
  returns_definable_of_marks (K.named_marks i h)

theorem unique (h : Access V B O) (hx : (a,x,y) ∈ K.graph i) (hy : (a,x,z) ∈ K.graph i) : y = z := by
  obtain ⟨hx,hy',T,u,hu,h₀,h₁⟩ := hx
  obtain ⟨_,hz,U,v,hv,k₀,k₁⟩ := hy
  have hD := Recovery.segment_maps hu (h₀.symm ▸ (K.inside i hx).2) (h₁.symm ▸ (K.inside i hy').2)
    (show sliceAt (K.insideArc i) a ⊆ O from sdiff_subset)
  have kD := Recovery.segment_maps hv (k₀.symm ▸ (K.inside i hx).2) (k₁.symm ▸ (K.inside i hz).2)
    (show sliceAt (K.insideArc i) a ⊆ O from sdiff_subset)
  have hh := Analytic.unique_endpoint (Y := sliceAt (K.W i) a) (h.rules.analytic a (K.inside i hx).1)
    hu hv (h₀.trans k₀.symm) hD kD (h₁.symm ▸ hy') (k₁.symm ▸ hz)
    (fun t ht => (hu.inside t ht).2) (fun t ht => (hv.inside t ht).2)
  exact h₁.symm.trans (hh.2.trans k₁)

theorem fixed_mark (hr : ∀ a ∈ B, Represents (field V a) O) :
    ((a,x,x),y) ∈ K.marks i ↔ (a,x) ∈ K.W i ∧ (a,x,y) ∈ pairs V B O := by
  constructor
  · rintro ⟨hx,_,T,η,h,h₀,h₁,hy⟩
    have hc : Circuit (field V a) O x η T := by
      refine ⟨⟨h.lt,h.deriv,h.regular,?_⟩,(K.inside i hx).2,h₀,h₁⟩
      exact fun q hq => ⟨(h.inside q hq).1,fun he => (h.inside q hq).2 (he.symm ▸ hx)⟩
    exact ⟨hx,(K.inside i hx).1,_,hc.orbit,hc.maps.image_subset,hc.starts,hy⟩
  rintro ⟨hw,ha,C,hC,hs,hx,hy⟩
  obtain ⟨T,η,h,he⟩ := hr a ha _ hC hs x hx
  have hη := h.travel (H := sliceAt (K.W i) a) hw (he.symm ▸ K.once a ha C hC hs i)
  exact ⟨hw,hw,T,η,hη,h.start,h.stop,he.symm ▸ hy⟩

theorem fixed (hr : ∀ a ∈ B, Represents (field V a) O) :
    (a,x,x) ∈ K.graph i ↔ (a,x) ∈ K.W i ∧ (a,x,x) ∈ pairs V B O := by
  rw [← K.fixed_mark i hr]
  constructor
  · rintro ⟨hx,hy,T,η,h,h₀,h₁⟩
    exact ⟨hx,hy,T,η,h,h₀,h₁,0,left_mem_Icc.mpr h.lt.le,h₀⟩
  exact fun h => ⟨h.1,h.2.1,h.2.2.travel⟩

end Sections
end Speissegger.Cycles
