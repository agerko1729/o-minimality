module

public import PeriodPathIntegral.Velocity
public import PeriodPathIntegral.Formula

@[expose] public section

/-!
# Integral of a logarithmic differential along an arbitrary tame singular edge
-/

noncomputable section

namespace SharpPeriods.PathIntegral

open Set Function MeasureTheory Filter PathCocycles
open scoped Topology
set_option autoImplicit false

open SharpLN.LN Cycles Volumes
variable {m d : ℕ} (g : RealSpace 1 → RealSpace m)
variable {g} (h : Signs (mapGraph (simplex 1) g) d) (q : ContinuousOn g (simplex 1))
  (A : RealSpace m →L[ℝ] ℂ) (b : ℂ) (p : Arc ℂ) (hp : ∀ t,p t≠0)
  (e : ∀ t : unitInterval,A (g (axis t.val))-b=p t)
include h q hp e

theorem affine :
    IntervalIntegrable (fun x => A (velocity g (axis x))/(A (g (axis x))-b)) volume 0 1 ∧
    (∫ x in (0:ℝ)..1,A (velocity g (axis x))/(A (g (axis x))-b))=increment p ∧
    (∫ y in simplex 1,A (velocity g y)/(A (g y)-b))=increment p := by
  obtain ⟨s,hs,hg⟩ := regular h
  let f := fun t => A (g (axis t))-b
  let d := fun t => A (velocity g (axis t))
  have a : ∀ x∈Ioo 0 1 \ s,HasDerivAt f (d x) x :=
    fun x hx => (A.hasFDerivAt.comp_hasDerivAt x (derivative g (hg x hx))).sub_const b
  have t := formula p hp f d e hs.countable a (integrable (A.integrable_comp (velocity_integrable h q)))
  exact ⟨t.1,t.2,(integral (fun x => A (velocity g x)/(A (g x)-b))).symm.trans t.2⟩


end SharpPeriods.PathIntegral
