module

public import Speissegger.COne.Compatible

@[expose] public section

/-! # A partial planar field given by a single first-order graph -/

noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.Subanalytic
open Dulac DulacOmin

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {V : E → Plane}

theorem Global.velocity (h : Global (graphOn D V)) : Respects (D.indicator V) :=
  (COne.global_indicator COne.Projects.plane h).1

theorem Global.total (h : Global (graphOn univ V)) : Respects V := by
  have H : Respects (univ.indicator V) := Global.velocity h
  rwa [indicator_univ] at H

end Speissegger.Subanalytic
