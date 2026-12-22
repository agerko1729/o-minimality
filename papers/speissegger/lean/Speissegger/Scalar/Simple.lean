/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneUnit, SceneCaseRoot)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields analytic on the square. -/
module

public import Speissegger.Scalar.Actions

@[expose] public section

/-! # Covering a regular scalar chart with order at most one -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Scalar.SimpleChart
open Diagonal Dulac

variable {𝒱 : System} {U : Generic 𝒱.Index} (A : SimpleChart 𝒱 U)

def gain := Action.gain A.l A.B A.t
def current := Scene.Damping.arg A.r A.a A.t

theorem gain_pos : ∀ᶠ x in U.tested, 0 < A.gain x :=
  A.positive.mono fun _ h => mul_pos h (Real.exp_pos _)

theorem ordinary (hn : A.f ((A.point,0),A.y) ≠ 0 ∨
    A.l ≠ 0 ∧ ∃ L, Tendsto A.gain U.tested (𝓝 L)) : Scalar.covered 𝒱 U := by
  let z := fun x => A.z x - A.y
  let f := fun w : KernelArg A.Q.X A.n => A.f ((w.1,w.2.1),w.2.2+A.y)
  let F := Scene.box A.r A.powers A.l f
  let q := fun u => ((A.a u).1,(A.a u).2,A.B u)
  have ha : AnalyticAt ℝ f (A.point,0,0) := by
    let v := fun w : KernelArg A.Q.X A.n => ((w.1,w.2.1),w.2.2+A.y)
    have hv : AnalyticAt ℝ v (A.point,0,0) :=
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
        ((analyticAt_snd.comp analyticAt_snd).add analyticAt_const)
    exact A.analytic.comp_of_eq hv (by simp)
  have he (x) : argument F q A.t z x = ((A.current x).1,(A.current x).2,z x) :=
    Prod.ext rfl (Prod.ext (box_X _ _ _ _ (A.a x.1) _ _) rfl)
  have hz : Tendsto z U.tested (𝓝 0) := by
    simpa only [sub_self] using A.state_limit.sub_const A.y
  have hl : Tendsto (argument F q A.t z) U.tested (𝓝 (A.point,0,0)) :=
    (A.limit.fst_nhds.prodMk_nhds (A.limit.snd_nhds.prodMk_nhds hz)).congr'
      (.of_forall fun x => (he x).symm)
  have hg (x) : F.gain (q x.1) (A.t x) = A.gain x := box_gain ..
  have hv : ∀ᶠ x in U.tested, speed z x (𝒱.V x.1 x.2) =
      F.gain (q x.1) (A.t x)*F.f (argument F q A.t z x)*speed A.t x (𝒱.V x.1 x.2) := by
    filter_upwards [A.motion] with x hx
    rw [he,hg]
    simpa only [F,Scene.box,f,Prod.mk.eta,z,sub_add_cancel,speed_sub,gain,current] using hx
  have hr := box_grid A.r A.powers A.l f
  rcases hn with hn|⟨hn,L,hL⟩
  · have hn' : F.f (A.point,0,0) ≠ 0 := by simpa only [F,Scene.box,f,zero_add] using hn
    exact (A.frame.shift A.y).box F q hr ha hn' hl (A.positive.mono fun _ h => h.le) hv
  have hw : 0 < F.r := by
    have he : F.r = |(A.l:ℝ)| := box_r ..
    rw [he]
    exact abs_pos.mpr (by exact_mod_cast hn)
  exact (A.frame.shift A.y).limited F q hr ha hw hl (hL.congr' (.of_forall fun x => (hg x).symm)) hv

/-- Nonzero and simple-root cases, for arbitrary gain. -/
theorem covered (h : A.f ((A.point,0),A.y) ≠ 0 ∨ Root.slope A.f ((A.point,0),A.y) ≠ 0) :
    Scalar.covered 𝒱 U := by
  by_cases hz : A.f ((A.point,0),A.y) = 0
  swap
  · exact A.ordinary (.inl hz)
  obtain ⟨D⟩ := Root.normalize A.r A.l A.analytic hz (h.resolve_left (not_not.mpr hz))
  by_cases hl : A.l = 0
  · exact Damping.cover D A.frame A.limit A.state_limit A.smooth A.powers A.positive hl A.motion
  rcases A.tracked.trichotomy A.gain_pos with h₀|hbig|⟨L,_,hL⟩
  · exact A.ordinary (.inr ⟨hl,0,h₀⟩)
  · obtain ⟨W⟩ := Action.exists_data D.clock U A.a A.B A.t hl A.limit A.positive hbig
    exact ActionRoot.cover D W A.powers A.frame A.state_limit A.smooth A.motion
  exact A.ordinary (.inr ⟨hl,L,hL⟩)

end Speissegger.Scalar.SimpleChart
