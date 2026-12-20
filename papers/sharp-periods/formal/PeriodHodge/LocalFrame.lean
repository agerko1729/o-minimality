module

public import PeriodHodge.Pure

@[expose] public section

/-!
# Local generating frames and Griffiths transversality
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r : ℕ} {A P B : ℂ → Mat r} {z : ℂ}

/-- `B` is an adapted local frame, with the fixed coordinate
projection `E` selecting the columns spanning the step. It suffices
to check transversality on these columns. -/
theorem Transverse.of_frame (E : Mat r) (hn : A z * P z = P z)
    (hb : AnalyticAt ℂ B z) (hu : IsUnit (B z))
    (him : ∀ᶠ w in 𝓝 z, P w * (B w * E) = B w * E ∧
      E * ((B w)⁻¹ * P w) = (B w)⁻¹ * P w)
    (ht : A z * (deriv B z * E) = deriv B z * E) : Transverse A P z := by
  let C := fun w => B w * E
  let V := fun w => (B w)⁻¹
  let R := fun w => C w * V w
  have hc : AnalyticAt ℂ C z := hb.mul analyticAt_const
  have hv : AnalyticAt ℂ V z := (analytic_inv hu).comp hb
  have he : ∀ᶠ w in 𝓝 z, SameImage (P w) (R w) := by
    filter_upwards [him, unit_near hb.continuousAt hu] with w hw hw'
    have h := (isUnit_iff_isUnit_det _).mp hw'
    dsimp only [SameImage, R, C, V]
    constructor
    · rw [← mul_assoc, hw.1]
    · rw [mul_assoc, mul_assoc, hw.2, ← mul_assoc, mul_nonsing_inv _ h, one_mul]
  refine ⟨R, hc.mul hv, he, ?_⟩
  have hd : deriv C z = deriv B z * E := (hb.differentiableAt.hasDerivAt.mul_const E).deriv
  have hr : deriv R z = deriv C z * V z + C z * deriv V z :=
    deriv_fun_mul hc.differentiableAt hv.differentiableAt
  have k : A z * C z = C z := by
    have h : P z * C z = C z := him.self_of_nhds.1
    rw [← h, ← mul_assoc, hn]
  rw [← mul_assoc, hr, mul_add, ← mul_assoc (A z), hd, ht, ← mul_assoc (A z), k]

/-- Local data on a complex parameter curve can be pulled back along
any holomorphic reparametrization, including a ramified one. -/
theorem Transverse.comp {γ : ℂ → ℂ} (h : Transverse A P (γ z)) (ha : AnalyticAt ℂ γ z) :
    Transverse (A ∘ γ) (P ∘ γ) z := by
  obtain ⟨R, hr, he, hd⟩ := h
  refine ⟨R ∘ γ, hr.comp ha, ha.continuousAt.eventually he, ?_⟩
  have e : deriv (R ∘ γ) z = deriv γ z • deriv R (γ z) :=
    (hr.differentiableAt.hasDerivAt.scomp z ha.differentiableAt.hasDerivAt).deriv
  rw [e, smul_mul_assoc, mul_smul_comm]
  exact congrArg (fun x : Mat r => deriv γ z • x) hd

end SharpPeriods.Hodge
