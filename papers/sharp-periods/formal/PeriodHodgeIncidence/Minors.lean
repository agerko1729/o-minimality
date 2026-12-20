module

public import PeriodWeightRetractions
public import PeriodHodgeFlags

@[expose] public section

/-!
# Nonvanishing of a holomorphic minor at one point bounds its zero set
-/

noncomputable section

namespace SharpPeriods.HodgeIncidence

open Set Function Filter Matrix
open Hodge (Vec)
open scoped Classical Topology
set_option autoImplicit false
variable {a b n : ℕ} {D : Set ℂ}


theorem zeros {f : ℂ → ℂ} (d : IsPreconnected D) (u : AnalyticOnNhd ℂ f D)
    {z : ℂ} (s : z∈D) (t : f z≠0) : {w∈D | f w=0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_iff_nhdsNE.mpr
  intro y h
  apply inf_principal_eq_bot.mpr
  have m : ¬∃ᶠw in 𝓝[≠] y,f w=0 := fun g => t (u.eqOn_zero_of_preconnected_of_frequently_eq_zero d h.1 g s)
  exact (not_frequently.mp m).mono fun _ k r => k r.2

variable (E : Module.Basis (Fin a) ℂ (Vec a)) (v : Fin n → Vec a) (r : Fin n → Fin a)
theorem independent (h : HodgeFlags.plucker E v r≠0) : LinearIndependent ℂ v := by
  let t := LinearMap.pi fun j => E.dualBasis (r j)
  exact LinearIndependent.of_comp t (Matrix.linearIndependent_rows_of_det_ne_zero h)

variable (f : ℂ → Fin n → Vec a) (h : ∀i,AnalyticOnNhd ℂ (fun w => f w i) D)
include h
theorem analytic : AnalyticOnNhd ℂ (fun w => HodgeFlags.plucker E (f w) r) D := by
  intro z s
  have m (i j) : AnalyticAt ℂ (fun w => HodgeFlags.matrix E (f w) r i j) z :=
    ((E.dualBasis (r j)).toContinuousLinearMap.analyticAt _).comp (h i z s)
  simp only [HodgeFlags.plucker,Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => m (σ i) i)

theorem dependent (d : IsPreconnected D) {z : ℂ} (s : z∈D) (t : LinearIndependent ℂ (f z)) :
    {w∈D | ¬LinearIndependent ℂ (f w)}.Countable := by
  let F := Pi.basisFun ℂ (Fin a)
  obtain ⟨r,g⟩ := HodgeFlags.pivot F _ t
  apply (zeros d (analytic F r f h) s g).mono
  rintro y ⟨w,v⟩
  exact ⟨w,by_contra fun b => v (independent F _ _ b)⟩


end SharpPeriods.HodgeIncidence
