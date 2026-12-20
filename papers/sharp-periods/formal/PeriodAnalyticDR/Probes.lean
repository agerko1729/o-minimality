module

public import PeriodHodgeSheaf.Kernel

@[expose] public section

/-!
# Regular functions detect holomorphic maps on a neighborhood
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable {n m : ℕ} {p q : Vec n → Points X} {z : Vec n}

theorem probe_congr (hp : Probe p z) (e : p =ᶠ[𝓝 z] q) : Probe q z := by
  refine ⟨hp.continuous.congr_of_eventuallyEq e.symm, fun U hu a => ?_⟩
  rw [← e.self_of_nhds] at hu
  exact (hp.analytic U hu a).congr (e.fun_comp (Op.value U a))

theorem probe_comp {f : Vec n → Vec m} {v : Vec m → Points X} (hf : AnalyticAt ℂ f z)
    (hv : Probe v (f z)) : Probe (v ∘ f) z :=
  ⟨hv.continuous.comp hf.continuousAt, fun U hu a => (hv.analytic U hu a).comp hf⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

include M in
/-- An étale chart factors the probe locally through an analytic
map to coordinates. Thus one neighborhood works for all tests by
regular functions. -/
theorem probe_near (hp : Probe p z) : ∀ᶠ w in 𝓝 z, Probe p w := by
  obtain ⟨C, hx⟩ := AlgebraicBundle.neighborhood M (p z)
  obtain ⟨t, D, b, _, hi, _, _, hu, _⟩ := C.near _ hx Set.univ Filter.univ_mem
  let f := C.coord t D ∘ p
  have hf : AnalyticAt ℂ f z := (C.coord_probe t D hp hu.1).1
  have h := hp.continuous.eventually ((C.open_region t D b).mem_nhds hu)
  have e : C.path t D ∘ f =ᶠ[𝓝 z] p := h.mono fun _ hw => C.inverse t D b hw
  filter_upwards [hf.eventually_analyticAt, h, eventually_eventually_nhds.mpr e] with w hw hw' he
  exact probe_congr (probe_comp hw (C.probe t D (hi hw'.2.2.2))) he

end SharpPeriods.AnalyticDR
