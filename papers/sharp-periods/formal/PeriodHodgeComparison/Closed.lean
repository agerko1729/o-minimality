module

public import PeriodHodgeComparison.Differential
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# The analytic de Rham kernel at the beginning of the complex
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

variable {F : Connection M} {x : Schemes.Point X} {s u : Field M}

theorem kernel_congr (hs : s ∈ kernel F x) (e : ∀ᶠ y in 𝓝 x, s y = u y) : u ∈ kernel F x := by
  intro O ho g hg
  filter_upwards [e, hs O ho g hg] with y hy k
  rw [← hy, ← e.self_of_nhds]
  exact k

theorem closed_congr (hs : Closed F x s) (e : ∀ᶠ y in 𝓝 x, s y = u y) : Closed F x u := by
  refine ⟨fun a => (hs.1 a).congr (a.germ e), fun a => ?_⟩
  rw [TangentProbe.covariant, ← (a.germ e).fderiv_eq]
  exact hs.2 a

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem kernel_near (h : s ∈ kernel F x) : ∀ᶠ y in 𝓝 x, s ∈ kernel F y := by
  obtain ⟨D, hx, _⟩ := solutions F x Filter.univ_mem
  have e := const_of_kernel D hx h
  filter_upwards [D.opened.mem_nhds hx, eventually_eventually_nhds.mpr e] with y hy ey
  exact kernel_congr (constant_mem D hy _) (ey.mono fun _ h => h.symm)

theorem kernel_unique (hs : s ∈ kernel F x) (hu : u ∈ kernel F x) (he : s x = u x) :
    ∀ᶠ y in 𝓝 x, s y = u y := by
  obtain ⟨D, hx, _⟩ := solutions F x Filter.univ_mem
  filter_upwards [const_of_kernel D hx hs, const_of_kernel D hx hu] with y h₁ h₂
  rw [h₁, h₂, he]

/-- Vanishing of the analytic covariant derivative near a point
makes every local contraction constant there. A connected chart
ball suffices, without a global flat frame. -/
theorem kernel_of_closed (h : ∀ᶠ y in 𝓝 x, Closed F y s) : s ∈ kernel F x := by
  intro O ho g hg
  let W := {y | Closed F y s ∧ O ∈ 𝓝 y}
  have hw : W ∈ 𝓝 x := h.and (eventually_eventually_nhds.mpr ho)
  obtain ⟨C, hc⟩ := AlgebraicBundle.neighborhood M x
  obtain ⟨t, D, b, hb, hi, he, hm, hx, _⟩ := C.near x hc W hw
  let p := C.path t D
  let f := fun z => s (p z) (g (p z))
  have hh (z : Vec C.n) (hz : z ∈ Metric.ball 0 b) :
      AnalyticAt ℂ f z ∧ fderiv ℂ f z = 0 := by
    let a : TangentProbe F (p z) := ⟨_, p, z, rfl, C.probe t D (hi hz), O, (hm hz).2, g, hg⟩
    exact ⟨(hm hz).1.1 a, (hm hz).1.2 a⟩
  have hconst {z} (hz : z ∈ Metric.ball (0 : Vec C.n) b) : f z = f 0 :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun z hz => (hh z hz).1.differentiableAt.differentiableWithinAt) (fun z hz => (hh z hz).2)
      hz (Metric.mem_ball_self hb)
  filter_upwards [(C.open_region t D b).mem_nhds hx] with y hy
  have k : f (C.coord t D y) = f 0 := hconst hy.2.2.2
  let a := fun w => s w (g w)
  exact (congrArg a (C.inverse t D b hy).symm).trans (k.trans (congrArg a he))

theorem kernel_iff_closed : s ∈ kernel F x ↔ ∀ᶠ y in 𝓝 x, Closed F y s :=
  ⟨fun h => (kernel_near h).mono (fun _ hy => closed_of_kernel F hy), kernel_of_closed⟩

end SharpPeriods.HodgeComparison
