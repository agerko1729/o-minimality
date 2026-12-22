module

public import Speissegger.Prepare.Algebra

@[expose] public section

/-! # Differentiating the prepared base functions -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type} {U : Generic α} {f : RealAt α}

theorem eval_basis {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    L x = ∑ i, L (Pi.single i 1) * x i := by
  have hh : (∑ i, x i • Pi.single i (1:ℝ)) = x := by
    simp [← Pi.single_smul,Finset.univ_sum_single]
  nth_rw 1 [← hh]
  simp [map_sum,map_smul,mul_comm]

theorem Bounded.derivative {l : ℝ} (h : Bounded U f l) : Factor U (dx f) := by
  classical
  obtain ⟨A⟩ := h
  let P := fun i x => fderiv ℝ A.read x (Pi.single i 1)
  have hp (i) : AnalyticAt ℝ (P i) A.p :=
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1 : A.I → ℝ)).analyticAt _).comp
      A.analytic.fderiv
  have hv : Bounded U A.x A.p := Bounded.vector A.controlled (A.limit.mono_left U.line_le)
  let d := fun z i => dx (fun t => A.x t i) z
  have hh : Factor U (fun z => ∑ i, P i (A.x z) * d z i) :=
    Factor.sum _ fun i _ => ((hv.comp (hp i)).factor).mul (Factor.expr (A.controlled i).derivative)
  refine hh.congr ?_
  filter_upwards [U.near A.equal, A.limit.eventually A.analytic.eventually_analyticAt,
    eventually_all.mpr fun i => (A.controlled i).hasDeriv] with z he ha hd
  have he' : (fun x => f (z.1,x)) =ᶠ[𝓝 z.2] (fun x => A.read (A.x (z.1,x))) := he
  have hz : HasDerivAt (fun t => A.x (z.1,t)) (d z) z.2 := hasDerivAt_pi.mpr hd
  have hk := (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt z.2 hz).congr_of_eventuallyEq he'
  exact (eval_basis (fderiv ℝ A.read (A.x z)) (d z)).symm.trans hk.deriv.symm

theorem Factor.derivative (h : Factor U f) : Factor U (dx f) := by
  obtain ⟨q,v,l,hq,hv,hl,he⟩ := h
  refine (((expr hq.derivative).mul (unit hv hl)).add ((expr hq).mul hv.derivative)).congr ?_
  filter_upwards [U.near he,hq.hasDeriv,(unit hv hl).hasDeriv] with z e h k
  exact ((h.mul k).congr_of_eventuallyEq e).deriv.symm

end Speissegger.Prepare
