module

public import Hilbert16.Interior.SceneReal

@[expose] public section

/-! # Analytic presentation in two small monomial arguments -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Profiles

variable {α ι : Type} [Fintype ι]

/-- The two moving arguments tend to zero, and their product depends
only on the parameter. Identities and limits use the base filter. -/
structure Presentation (U : Generic α) (f : Line α → ι → ℝ) (f₀ : ι → ℝ) where
  E : FiniteSpace
  b : α → E.X
  b₀ : E.X
  z : RealAt α
  w : RealAt α
  hz : RealExpr U z
  hw : RealExpr U w
  b_limit : Tendsto (fun t : Line α => b t.1) U.base (𝓝 b₀)
  z_limit : Tendsto z U.base (𝓝 0)
  w_limit : Tendsto w U.base (𝓝 0)
  B : α → ℝ
  product : ∀ᶠ t in U.base, z t * w t = B t.1
  F : E.X × (ℝ × ℝ) → (ι → ℝ)
  analytic : AnalyticAt ℝ F (b₀,(0,0))
  origin : F (b₀,(0,0)) = f₀
  equal : ∀ᶠ t in U.base, f t = F (b t.1,(z t,w t))

end Speissegger.Profiles
