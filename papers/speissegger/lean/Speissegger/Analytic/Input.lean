module

public import Speissegger.Prepare.Family
public import Speissegger.Recovery.Compact
public import Speissegger.Terminal.State

@[expose] public section

/-!
# Inputs for the scalar reduction

Analyticity in the open square and one point of horizontal activity
per fibre suffice for generic regularity. The closed square is used
when choosing a limit for the parameters and position.
-/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Analytic
open Projection Dulac Recovery

theorem horizontal_thin (S : Scalar.System)
    (hA : ∀ a, AnalyticOnNhd ℝ (S.V a) (square a))
    (h : ∀ a, ∃ q ∈ square a, (S.V a q).1 ≠ 0) :
    thin (fun a q => (S.V a q).1 = 0) := by
  intro a
  refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  have ha : AnalyticOnNhd ℝ (fun p => (S.V a p).1) (square a) :=
    fun p hp => analyticAt_fst.comp (hA a p hp)
  have he : (fun p => (S.V a p).1) =ᶠ[𝓝 q] 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hq] with p hp
    exact hp.2
  obtain ⟨p,hp,hn⟩ := h a
  exact hn (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected (interior_subset hq).1 he hp)

theorem regular (S : Scalar.System) (U : Generic S.Index)
    (hA : ∀ a, AnalyticOnNhd ℝ (S.V a) (square a))
    (h : ∀ a, ∃ q ∈ square a, (S.V a q).1 ≠ 0) (hv : Known square S.V) :
    Terminal.Regular S U := by
  let P := Patch.whole U
  have ht : Track U (fun x => (S.V x.1 x.2).1) :=
    ⟨P,hv.fst.restrict P.decides.yes fun _ _ h => h.1⟩
  exact ⟨ht,ht.lift_ne (U.avoids _ (hv.fst.eq (Known.const encoded 0)) (horizontal_thin S hA h))⟩

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane}

theorem compact_regular (hB : IsCompact B)
    (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (U : Generic (compactSystem B V h).Index) : Terminal.Regular (compactSystem B V h) U :=
  regular _ U (compact_fibre h) (fun a => a.property.2) (compact_velocity hB h)

theorem initial_eq {α : Type} (U : Generic α) (x : Point α) :
    (Terminal.State.initial U).z x = x.2.2 := by simp [Terminal.State.z,Terminal.State.initial]

/-- Both velocity components are analytic functions of the initial
state, the horizontal coordinate and the limiting parameters. -/
theorem compact_inputs (hB : IsCompact B)
    (h : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (U : Generic (compactSystem B V h).Index) :
    ∃ y, Tendsto (Terminal.State.initial U).z U.tested (𝓝 y) ∧
      Prepare.Family U (Terminal.State.initial U).z y (fun x => ((compactSystem B V h).V x.1 x.2).1) ∧
      Prepare.Family U (Terminal.State.initial U).z y (fun x => ((compactSystem B V h).V x.1 x.2).2) := by
  let S := compactSystem B V h
  let D := Terminal.State.initial U
  let a : S.Index → A := fun p => p.val
  let X := fun z : Point S.Index => (a z.1,z.2)
  have hr : B ×ˢ Metric.closedBall (0 : Plane) 1 ∈ U.filter.map X :=
    U.inside.mono (fun z hz => ⟨z.1.property.1,Metric.ball_subset_closedBall hz⟩)
  obtain ⟨q,hq,ht⟩ := (hB.prod (isCompact_closedBall _ _)).ultrafilter_le_nhds' _ hr
  change Tendsto X U.filter (𝓝 q) at ht
  have h₁ : Tendsto (fun t : Line S.Index => a t.1) U.line (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp ht
  have h₂ : Tendsto (Prod.snd : Line S.Index → ℝ) U.line (𝓝 q.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto q).comp ht
  have h₃ : Tendsto D.z U.tested (𝓝 q.2.2) := by
    apply D.track.lift
    exact (((continuous_snd.comp continuous_snd).tendsto q).comp ht).congr'
      (.of_forall fun x => (initial_eq U x).symm)
  let β := fun t : Line S.Index => (a t.1,t.2)
  let p := (q.1,q.2.1)
  have hb : Prepare.Bounded U β p :=
    (Prepare.Bounded.parameter a h₁).pair (Prepare.Bounded.expr (RealExpr.point U) h₂)
  let F := fun w : (A × ℝ) × ℝ => V (w.1.1,(w.1.2,w.2))
  have hF : AnalyticAt ℝ F (p,q.2.2) := by
    have hj : AnalyticAt ℝ (fun w : (A × ℝ) × ℝ => (w.1.1,(w.1.2,w.2))) (p,q.2.2) :=
      (analyticAt_fst.comp analyticAt_fst).prod ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
    exact (h q hq).comp_of_eq hj rfl
  have component (L : Plane →L[ℝ] ℝ) :
      Prepare.Family U D.z q.2.2 (fun x => L (S.V x.1 x.2)) := by
    let K : Prepare.Kernel U q.2.2 := ⟨pack (A × ℝ),β,p,hb,fun w => L (F w),(L.analyticAt _).comp hF⟩
    refine (Prepare.Family.kernel K).congr (.of_forall fun x => ?_)
    change L (V (a x.1,(x.2.1,(Terminal.State.initial U).z x))) = L (V (a x.1,x.2))
    rw [initial_eq]
  exact ⟨q.2.2,h₃,component (ContinuousLinearMap.fst ℝ ℝ ℝ),component (ContinuousLinearMap.snd ℝ ℝ ℝ)⟩

end Speissegger.Analytic
