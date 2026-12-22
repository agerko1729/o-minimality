module

public import Speissegger.Prepare.Mixed
public import Speissegger.Prepare.Relative

@[expose] public section

/-!
# Laurent monomials at a finite nonzero state

At such a state every small monomial has a small base coefficient.
In particular its analytic dependence on the state is regular.
-/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type} {U : Generic α} {z : Point α → ℝ} {y : ℝ}

theorem power_analytic {u : ℝ} (hu : u ≠ 0) (n : ℤ) :
    AnalyticAt ℝ (fun t : ℝ => t ^ n) u := by
  cases n with
  | ofNat n =>
    have h : AnalyticAt ℝ (fun t : ℝ => t ^ n) u := analyticAt_id.pow n
    simpa using h
  | negSucc n =>
    have h : AnalyticAt ℝ (fun t : ℝ => (t ^ (n+1))⁻¹) u :=
      (analyticAt_id.pow _).inv (pow_ne_zero _ hu)
    simpa using h

theorem Mixed.coefficients (A : Mixed U z) (hz : Tendsto z U.tested (𝓝 y)) (hy : y ≠ 0) :
    Bounded U (fun t i => A.c i t) 0 := by
  refine Bounded.pi fun i => (A.hc i).bounded (project_line ?_)
  have hh := (power_analytic hy (A.n i)).continuousAt.tendsto.comp hz
  have hd := (A.small i).div hh (zpow_ne_zero _ hy)
  simp only [zero_div] at hd
  refine hd.congr' ?_
  filter_upwards [hz.eventually_ne hy] with x h
  exact mul_div_cancel_right₀ _ (zpow_ne_zero _ h)

theorem Mixed.kernelize (A : Mixed U z) (hz : Tendsto z U.tested (𝓝 y)) (hy : y ≠ 0) :
    ∃ B : Kernel U y, B.value = A.value ∧ A.eval = B.eval z := by
  let X := A.E.X × (A.I → ℝ)
  let q : X × ℝ := ((A.p,0),y)
  let J : X × ℝ → X := fun x => (x.1.1,fun i => x.1.2 i * x.2 ^ A.n i)
  have hj : J q = (A.p,0) := by simp [J,q,Pi.zero_def]
  have ha : AnalyticAt ℝ J q := by
    have hc : AnalyticAt ℝ (fun x : X × ℝ => x.1.2) q :=
      analyticAt_snd.comp analyticAt_fst
    exact (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi fun i =>
      (analyticAt_pi_iff.mp hc i).mul ((power_analytic hy _).comp_of_eq analyticAt_snd rfl))
  let B : Kernel U y :=
    { E := pack X
      β := fun t => (A.β t,fun i => A.c i t)
      p := (A.p,0)
      bounded := A.bounded.pair (A.coefficients hz hy)
      F := A.F ∘ J
      analytic := A.analytic.comp_of_eq ha hj }
  exact ⟨B,congrArg A.F hj,rfl⟩

end Speissegger.Prepare
