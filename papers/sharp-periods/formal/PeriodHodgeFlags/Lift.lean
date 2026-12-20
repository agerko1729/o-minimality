module

public import PeriodHodgeFlags.Lowers

@[expose] public section

/-!
# Holomorphic coefficients in a moving frame
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open HodgeBundles Hodge
variable {n m r : ℕ} {z : Vec n} (v : Vec n → Fin m → Vec r)
  (h : ∀ i,AnalyticAt ℂ (fun y => v y i) z)

abbrev present := Flat.columns m r ∘ v

include h in
theorem regular_lift (hi : Function.Injective (present v z)) (u : Vec n → Vec r)
    (hu : AnalyticAt ℂ u z) (hm : ∀ᶠ y in 𝓝 z,u y ∈ (present v y).toLinearMap.range) :
    ∃ c : Vec n → Vec m,AnalyticAt ℂ c z ∧ (fun y => present v y (c y)) =ᶠ[𝓝 z] u := by
  obtain ⟨B,hB⟩ := (present v z).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let L := B.toContinuousLinearMap
  let M := fun y => LinearMap.toMatrix' (B.comp (present v y).toLinearMap)
  have he (y i j) : M y i j = L (v y j) i := by
    change B (present v y (Pi.single j 1)) i = _
    rw [← Pi.basisFun_apply,present,comp_apply,Flat.column]
    rfl
  have ha (i j) : AnalyticAt ℂ (fun y => M y i j) z := by
    simp only [he]
    exact analyticAt_pi_iff.mp ((L.analyticAt _).comp (h j)) i
  have hd : (M z).det ≠ 0 := by
    simp only [M,hB,LinearMap.toMatrix'_id,Matrix.det_one,ne_eq,one_ne_zero,not_false_eq_true]
  let c := fun y => if h : u y ∈ (present v y).toLinearMap.range then h.choose else 0
  have hc : (fun y => present v y (c y)) =ᶠ[𝓝 z] u := by
    filter_upwards [hm] with y hy
    rw [show c y = hy.choose from dite_eq_left hy]
    exact hy.choose_spec
  refine ⟨c,AnalyticAt.pi (fun i => RationalSections.analytic_solve (f := L ∘ u) ha hd
    (analyticAt_pi_iff.mp ((L.analyticAt _).comp hu)) ?_ i),hc⟩
  filter_upwards [hc] with y hy
  rw [show M y = _ from rfl,LinearMap.toMatrix'_mulVec]
  exact congrArg B hy

end SharpPeriods.HodgeFlags
