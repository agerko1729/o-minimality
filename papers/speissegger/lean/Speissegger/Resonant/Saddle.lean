module

public import Speissegger.Resonant.Expansion
public import Speissegger.Resonant.Passage
public import Speissegger.Logarithm

/-! # A genuine resonant saddle with an almost regular correspondence -/

@[expose] public section
noncomputable section
namespace Speissegger
open Resonant
set_option autoImplicit false

theorem resonant : Resonant.Saddle := by
  obtain ⟨C,hC⟩ := expansion_exists
  refine ⟨analytic_field,fun z => ⟨gain_pos z,chart_field z⟩,adapted,?_,correspondence,
    ⟨C,series,hC,fun j => ⟨rfl,rfl,degrees j⟩⟩,no_extension,hC.almostRegular⟩
  intro r hr
  have h := successor hr
  exact ⟨transit_unit hr,h,(h.leaf analytic_field (adapted.sections false)).oriented⟩

end Speissegger
