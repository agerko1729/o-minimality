module

public import PeriodHodgeFlags.Lift

@[expose] public section

/-!
# Testing transversality on any holomorphic frame
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open HodgeBundles Hodge
variable {n m r : ℕ} {z : Vec n} (v : Vec n → Fin m → Vec r)
  (h : ∀ i,AnalyticAt ℂ (fun y => v y i) z)

include h in
theorem tangent_span (hi : Function.Injective (present v z)) (u : Vec n → Vec r)
    (hu : AnalyticAt ℂ u z) (hm : ∀ᶠ y in 𝓝 z,u y ∈ (present v y).toLinearMap.range)
    (w : Vec n) (Y : Submodule ℂ (Vec r)) (hv : ∀ i,v z i ∈ Y)
    (ht : ∀ i,fderiv ℂ (fun y => v y i) z w ∈ Y) : fderiv ℂ u z w ∈ Y := by
  obtain ⟨c,hc,he⟩ := regular_lift v h hi u hu hm
  have hd : DifferentiableAt ℂ v z := (AnalyticAt.pi h).differentiableAt
  have ha : DifferentiableAt ℂ (present v) z := (Flat.columns _ _).differentiableAt.comp z hd
  have hm : fderiv ℂ (present v) z w = Flat.columns m r (fun i => fderiv ℂ (fun y => v y i) z w) := by
    rw [present,fderiv_comp z (Flat.columns _ _).differentiableAt hd,ContinuousLinearMap.fderiv,
      ContinuousLinearMap.comp_apply]
    congr 1
    funext i
    exact (congrArg (fun a => a w) (fderiv_apply hd i)).symm
  rw [← he.fderiv_eq,fderiv_clm_apply ha hc.differentiableAt,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,hm]
  exact Y.add_mem (Flat.within _ _ hv _) (Flat.within _ _ ht _)

end SharpPeriods.HodgeFlags
