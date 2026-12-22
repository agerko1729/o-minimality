module

public import Speissegger.Prepare.Family
public import Speissegger.Prepare.Mixed
public import Speissegger.Terminal.Change

@[expose] public section

/-! # Two forms of the direction in an affine state coordinate -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger
open Prepare Terminal

variable {α : Type} {U : Generic α} {z w : Point α → ℝ} {v y : ℝ}
  {P Q : Point α → ℝ} {g : RealAt α}

namespace Prepare.Family

theorem translate (h : Family U z y Q) (hb : Bounded U g y)
    (he : ∀ᶠ x in U.tested, z x = g (project x) + w x) : Family U w 0 Q :=
  h.change ((Kernel.base hb 0).add (Kernel.coordinate U 0)) (add_zero y) he

theorem scale (h : Family U z 0 Q) (hr : Bounded U g 0)
    (he : ∀ᶠ x in U.tested, z x = g (project x) * w x) (v : ℝ) : Family U w v Q :=
  h.change ((Kernel.base hr v).mul (Kernel.coordinate U v)) (zero_mul v) he

theorem quotient (h : Family U z y Q) (hg : Factor U g) (A : Kernel U y) (hn : A.value ≠ 0)
    (he : ∀ᶠ x in U.tested, P x = g (project x) * A.eval z x) : Family U z y (Q/P) := by
  obtain ⟨s,B,hs,hb⟩ := h
  refine ⟨s/g,B.div A hn,hs.div hg,?_⟩
  filter_upwards [hb,he] with x b a
  change Q x / P x = s (project x) / g (project x) * (B.eval z x / A.eval z x)
  rw [b,a,mul_div_mul_comm]

end Prepare.Family

namespace Singular

/-- Horizontal velocity factors into a monomial and a unit.
Both components are still analytic state families. -/
structure Annulus (U : Generic α) (P Q : Point α → ℝ) where
  D : State U
  small : Tendsto D.z U.tested (𝓝 0)
  horizontal : Family U D.z 0 P
  vertical : Family U D.z 0 Q
  g : RealAt α
  factor : Factor U g
  k : ℕ
  A : Mixed U D.z
  active : A.value ≠ 0
  present : ∀ᶠ x in U.tested, P x = g (project x) * D.z x ^ k * A.eval x

def SmoothSlope (U : Generic α) (P Q : Point α → ℝ) :=
  ∃ (D : State U) (v : ℝ), Tendsto D.z U.tested (𝓝 v) ∧ Family U D.z v (Q/P)

def Resolved (U : Generic α) (P Q : Point α → ℝ) :=
  SmoothSlope U P Q ∨ Nonempty (Annulus U P Q)

theorem shift_back (D : State U) (hg : Factor U g) :
    ∀ᶠ x in U.tested, D.z x = g (project x) + (D.shift hg).z x := by
  filter_upwards [D.shift_z hg] with x h
  rw [h,add_sub_cancel]

theorem scale_back (D : State U) (hg : Factor U g) (hn : ∀ᶠ t in U.base, g t ≠ 0) :
    ∀ᶠ x in U.tested, D.z x = g (project x) * (D.scale hg hn).z x := by
  filter_upwards [D.scale_z hg hn,U.from_base.eventually hn] with x h e
  rw [h,mul_div_cancel₀ _ e]

end Singular
end Speissegger
