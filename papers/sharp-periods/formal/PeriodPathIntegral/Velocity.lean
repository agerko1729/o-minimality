module

public import PeriodPathIntegral.Line

@[expose] public section

/-!
# Absolute convergence of the velocity of a continuous tame simplex
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function MeasureTheory Filter PathCocycles
open scoped Topology
set_option autoImplicit false

open SharpLN.LN Cycles Volumes
variable {m d : ℕ} (g : RealSpace 1 → RealSpace m)
def velocity (y : RealSpace 1) := (fderiv ℝ g y) (frame 1 0)

theorem coordinate (x : RealSpace 1) (i : Fin m) :
    minor (fun _ => i) (fderiv ℝ g x) = velocity g x i := by
  rw [minor_eq,Matrix.det_fin_one]
  rfl

theorem derivative {t : ℝ} (h : DifferentiableAt ℝ g (axis t)) :
    HasDerivAt (g ∘ axis) (velocity g (axis t)) t := by
  have q := h.hasFDerivAt.comp_hasDerivAt t axis.hasDerivAt
  rw [frame_one] at q
  exact q

variable {g} (h : Signs (mapGraph (simplex 1) g) d)
include h

theorem regular : ∃ s : Set ℝ, s.Finite ∧ ∀ t ∈ Ioo 0 1 \ s,DifferentiableAt ℝ g (axis t) := by
  let j := (simplex 1).indicator g
  have a := exceptional (Tests.total h)
  let s := (fun x : RealSpace 1 => x 0) '' {x | ¬DifferentiableAt ℝ j x}
  refine ⟨s,a.image _,fun t ht => ?_⟩
  have e : j =ᶠ[𝓝 (axis t)] g :=
    Filter.mem_of_superset (neighborhood ht.1) (fun x hx => Set.indicator_of_mem hx _)
  apply e.differentiableAt_iff.mp
  exact not_not.mp (fun b => ht.2 ⟨axis t,b,rfl⟩)

theorem velocity_integrable (q : ContinuousOn g (simplex 1)) :
    IntegrableOn (velocity g) (simplex 1) := by
  have c (i : Fin m) : IntegrableOn (fun x => velocity g x i) (simplex 1) := by
    simpa only [coordinate] using minor_integrable (fun _ => i) h (compact_simplex 1) q
  have e : velocity g=(fun x => ∑ i,velocity g x i • frame m i) := by
    funext x
    simpa only [Pi.basisFun_repr,frame] using ((Pi.basisFun ℝ (Fin m)).sum_repr (velocity g x)).symm
  rw [e]
  exact integrable_finsetSum _ (fun i _ => (c i).smul_const _)


end SharpPeriods.PathIntegral
