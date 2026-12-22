module

public import Speissegger.Intrinsic.Chart
public import Speissegger.Intrinsic.Agreement

/-! # Definability of intrinsic analytic fields and their planar coordinates -/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


theorem AnalyticField.extension (h : AnalyticField X) :
    ∃ Y, EqOn X Y globe ∧ AnalyticOnNhd ℝ Y globe := by
  let V := fun z : ℝ × Space => X z.2
  have ha := (h.intrinsic ({0}:Set ℝ)).extended
  refine ⟨fun z => extend V (0,z),fun _ hz => (extend_eq V 0 hz).symm,?_⟩
  intro p hp
  exact (ha (0,p) ⟨rfl,hp⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

theorem AnalyticField.definable (h : AnalyticField X) : DefMap sourceAtoms globe X := by
  obtain ⟨Y,he,ha⟩ := h.extension
  obtain ⟨U,_,hu,_,hg⟩ := compact_analytic_graph (T := sourceAtoms) globe_compact ha
  exact (DefMap.restrict hg globe_definable hu).congr he.symm

theorem AnalyticField.chart_definable (h : AnalyticField X) {n : Space} (hn : n ∈ globe) :
    DefMap sourceAtoms univ (chartField n X) := by
  have hp : DefMap sourceAtoms univ (paint n) := paint_definable (DefMap.const n) DefMap.var
  have hX := h.definable.comp hp (fun z _ => (paint_visible hn z).1)
  exact velocity_definable DefMap.var (reflect_definable (DefMap.const n) hX)

end Speissegger.Sphere
