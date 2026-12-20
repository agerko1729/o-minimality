module

public import PeriodAlgebraicBundle.Connection

@[expose] public section

/-! # A horizontal trivialization over the universal cover of a punctured disc -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

open Matrix

/-- A horizontal frame on the universal cover of the punctured
disc, together with the action of the positive deck generator. -/
structure DiscTransport (F : Connection M) {r : ℕ} (M₀ : Exponential.Mat r) where
  p : ℂ → Schemes.Point X
  b : ∀ z, Space r ≃ₗ[ℂ] Dual M (p z)
  analytic : ∀ z : ℂ, 0 < z.im → Probe (fun t : Space 1 => p (t 0)) (fun _ => z)
  flat : ∀ z : ℂ, 0 < z.im → ∀ v, ∃ O, IsOpen O ∧ p z ∈ O ∧ ∃ g : DualSection M,
    Horizontal F O g ∧ ∀ᶠ w in 𝓝 z, b w v = g (p w)
  periodic : ∀ z : ℂ, 0 < z.im → p (z+1) = p z
  shift : ∀ z : ℂ, 0 < z.im → ∀ v, HEq (b (z+1) v) (b z (M₀ *ᵥ v))

end SharpPeriods.AlgebraicBundle
