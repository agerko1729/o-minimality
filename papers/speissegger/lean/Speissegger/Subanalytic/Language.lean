module

public import Speissegger.Subanalytic.Compatible
public import DulacOmin.EndpointsLanguage
public import DulacOmin.Source

@[expose] public section

/-! # The ordered real field with restricted analytic functions -/

noncomputable section
open Set Filter FirstOrder.Language FirstOrder.Language.Structure DulacOmin
open scoped Topology
namespace Speissegger.Subanalytic

set_option autoImplicit false

abbrev ran := Named.language ∅ (fun _ => 1) false (fun _ => ∅)

theorem interpreted : Interprets sourceAtoms ran :=
  Named.interprets (fun t => t.property.elim) (fun _ _ ht => ht.elim)

variable {X E F G : Type} {p : Place X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Respects

theorem comp {g : F → G} {f : E → F} (hg : Respects g) (hf : Respects f) : Respects (g ∘ f) := by
  intro X p K h hh
  exact hg K (hf K hh)

theorem const (a : F) : Respects (fun _ : E => a) := by
  intro X p K f _
  exact K.maps_const a

theorem pi {ι : Type} [Fintype ι] {f : E → ι → ℝ}
    (hf : ∀ i, Respects (fun x => f x i)) : Respects f := by
  intro X p K g hg
  exact K.maps_pi fun i => K.of_maps (hf i K hg)

theorem equal {f g : E → ℝ} (hf : Respects f) (hg : Respects g) :
    Compatible {x | f x = g x} := by
  intro X p K h hh he
  exact K.eq (K.of_maps (hf K hh)) (K.of_maps (hg K hh)) he

theorem restricted {ι : Type} [Fintype ι] {a b : ι → ℝ} {F : (ι → ℝ) → ℝ}
    (hF : AnalyticOnNhd ℝ F (Icc a b)) : Respects ((Icc a b).indicator F) := by
  intro X p K f hf
  apply K.maps_real
  by_cases hh : ∀ᶠ x in p.u, f x ∈ Icc a b
  · have h : Icc a b ∈ p.u.map f := hh
    obtain ⟨c,hc,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
    refine K.congr (K.analytic hf (K.lift_maps hf ht) (hF c hc)) ?_
    filter_upwards [Compatible.box a b K hf hh] with x hx
    exact (Set.indicator_of_mem hx F).symm
  refine K.congr (K.const 0) ?_
  filter_upwards [Compatible.compl (Compatible.box a b) K hf (Ultrafilter.eventually_not.mpr hh)] with x hx
  exact (Set.indicator_of_notMem hx F).symm

end Respects

theorem functions {n : ℕ} (u : ran.Functions n) : Respects (funMap u : (Fin n → ℝ) → ℝ) := by
  change Respects (Named.opVal u)
  cases u with
  | constant a => exact Respects.const a
  | add =>
    intro X p K g hg
    exact K.maps_real (K.add (K.component hg 0) (K.component hg 1))
  | mul =>
    intro X p K g hg
    exact K.maps_real (K.mul (K.component hg 0) (K.component hg 1))
  | neg =>
    intro X p K g hg
    exact K.maps_real (K.neg (K.component hg 0))
  | restricted a b f hf => exact Respects.restricted hf
  | exp h => cases h
  | transition h _ => cases h

theorem relations {n : ℕ} (r : ran.Relations n) : Compatible {x : Fin n → ℝ | RelMap r x} := by
  change Compatible {x : Fin n → ℝ | Named.relVal r x}
  cases r with
  | lt =>
    intro X p K g hg ht
    exact K.lt (K.component hg 0) (K.component hg 1) ht
  | transition t => exact t.germ.property.elim
  | extra _ he => exact he.elim

theorem term {α : Type} (t : ran.Term α) {v : E → α → ℝ}
    (hv : ∀ i, Respects (fun x => v x i)) : Respects (fun x => t.realize (v x)) := by
  induction t with
  | var i => exact hv i
  | func f ts ih => exact Respects.comp (functions f) (Respects.pi ih)

end Speissegger.Subanalytic
