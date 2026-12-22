module

public import Speissegger.Prepare.Pi
public import Speissegger.Scalar.Charts

@[expose] public section

/-! # Encoded graphs and analytic realizations of the prepared data -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare
open Projection Dulac

variable {α E ι : Type} [Fintype ι] {U : Generic α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem trace_vector {f : Line α → ι → ℝ} (hf : ∀ i, Trace U (fun z => f z i)) :
    Trace U f := by
  choose I hI using hf
  have hi (i) : ∀ᶠ z in U.base, z.2 ∈ (I i).area z.1 := U.base_of (I i) fun _ _ h => h
  obtain ⟨J,hJ⟩ := U.ribbon (eventually_all.mpr hi)
  exact ⟨J, Known.pi J.encoded fun i => (hI i).restrict J.encoded fun p x h => hJ p x h i⟩

theorem trace_compact {f : Line α → ι → ℝ} {p : ι → ℝ} {g : (ι → ℝ) → E}
    (hf : Trace U f) (hl : Tendsto f U.base (𝓝 p)) (hg : AnalyticAt ℝ g p) :
    Trace U (g ∘ f) := by
  obtain ⟨r,hr,hg'⟩ := Metric.mem_nhds_iff.mp hg.eventually_analyticAt
  let s := r/2
  have hs : 0 < s := half_pos hr
  have ha : AnalyticOnNhd ℝ g (Metric.closedBall p s) := fun _ h =>
    hg' (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp h).trans_lt (half_lt_self hr)))
  let q := fun i (z : ι → ℝ) => s^2 - (z i - p i)^2
  have hq (i z) : AnalyticAt ℝ (q i) z :=
    analyticAt_const.sub ((((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt z).sub analyticAt_const).pow 2)
  have hp : Known (fun _ : α => Metric.ball p s) (fun _ => g) := by
    refine Known.boundedGraph q hq ?_ (isCompact_closedBall _ _) Metric.ball_subset_closedBall g ha
    intro x
    rw [Metric.mem_ball,dist_pi_lt_iff hs]
    refine forall_congr' fun i => ?_
    rw [Real.dist_eq]
    change |x i-p i| < s ↔ 0 < s^2-(x i-p i)^2
    rw [sub_pos,← sq_abs (x i-p i),sq_lt_sq₀ (abs_nonneg _) hs.le]
  obtain ⟨I,hI⟩ := hf
  obtain ⟨J,hJ⟩ := U.ribbon (hl.eventually (Metric.ball_mem_nhds p hs))
  let K := I.inter J
  exact ⟨K, (hI.restrict K.encoded fun _ _ h => h.1).compose hp fun p x h => hJ p x h.2⟩

theorem Bounded.trace {f : Line α → E} {p : E} (h : Bounded U f p) : Trace U f := by
  obtain ⟨A⟩ := h
  exact (trace_compact (trace_vector fun i => (A.controlled i).trace)
    A.limit A.analytic).congr A.equal.symm

theorem Bounded.represent {f : Line α → E} {p : E} (h : Bounded U f p) : Realized U (f ∘ project) := by
  obtain ⟨A⟩ := h
  have hr : Realized U (A.x ∘ project) := Realized.pi fun i => (A.controlled i).represent
  exact (hr.compact (A.limit.comp U.from_base) A.analytic).congr (U.from_base.eventually A.equal.symm)

namespace Factor
variable {f : RealAt α}

theorem trace (h : Factor U f) : Trace U f := by
  obtain ⟨q,v,a,hq,hv,_,he⟩ := h
  obtain ⟨I,hI⟩ := hq.trace.pair hv.trace
  have hr : Trace U (q*v) := ⟨I,hI.fst.mul hI.snd⟩
  exact hr.congr he.symm

theorem represent (h : Factor U f) : Realized U (f ∘ project) := by
  obtain ⟨q,v,a,hq,hv,_,he⟩ := h
  have h := (hq.represent.pair hv.represent).map (v := fun z : ℝ × ℝ => z.1*z.2)
    (Bridge.Code.first.mul Bridge.Code.second) (fun _ => analyticAt_fst.mul analyticAt_snd)
  exact h.congr (U.from_base.eventually he.symm)

theorem sign (h : Factor U f) (hn : ∀ᶠ t in U.base, f t ≠ 0) :
    ∃ e : Bool, ∀ᶠ t in U.base, 0 < Scene.sign e*f t := by
  by_cases hp : ∀ᶠ z in U.line, 0 < f z
  · exact ⟨true,by simpa [Scene.sign] using h.trace.lift_pos hp⟩
  have hv := ((hn.filter_mono U.line_le).and (Ultrafilter.eventually_not.mpr hp)).mono
    fun _ h => neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h.2) h.1)
  exact ⟨false,by simpa [Scene.sign] using h.neg.trace.lift_pos hv⟩

end Factor
end Speissegger.Prepare
