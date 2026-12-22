module

public import Speissegger.Singular.Numerator
public import Speissegger.Singular.Motion
public import Speissegger.Singular.Smooth
public import Speissegger.Terminal.Motion

@[expose] public section

/-!
# One annular calculation works before and after a shear

The velocity of the new log-state is computed in the old state.
When two numerator terms balance, it is the old horizontal
velocity that becomes regular.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare Terminal

variable (S : Scalar.System) {U : Generic S.Index} (W : State U)

def PowerMotion := ∃ (g : RealAt S.Index) (k : ℤ) (M : Mixed U W.z),
  Factor U g ∧ M.value ≠ 0 ∧ ∀ᶠ x in U.tested,
    dot S W.v x = g (project x) * W.z x ^ k * M.eval x * P S x

variable {S}

theorem Annulus.compare (H : Regular S U) (A : Annulus U (P S) (Q S))
    {r : RealAt S.Index} (hr : Factor U r)
    (he : ∀ᶠ x in U.tested, A.D.z x = r (project x) * W.z x) :
    Scalar.covered S U ∨ SmoothSlope U (P S) (Q S) ∨ PowerMotion S W := by
  rcases numerator A.D A.small (A.motion W hr he) with h | h | ⟨g,j,M,hg,hM,hm⟩
  · left
    apply H.stationary_log W
    filter_upwards [h,A.D.nonzero] with x hx hn
    exact (mul_eq_zero.mp hx).resolve_left hn
  · exact .inr (.inl (A.smooth h))
  right
  right
  let k := (j:ℤ)-(A.k:ℤ)-1
  let N := M.div A.A A.active
  let T := N.scale hr he
  have hn : T.value ≠ 0 := div_ne_zero hM A.active
  refine ⟨_,k,T,(hg.div A.factor).mul (hr.zpow k),hn,?_⟩
  filter_upwards [hm,A.present,A.D.nonzero,H.nz,N.scale_eval hr he,he] with x h₁ h₂ h₃ h₄ h₅ h₆
  have hh := power_quotient h₄ h₃ h₂ h₁
  change dot S W.v x = (g (project x) / A.g (project x)) * A.D.z x ^ k * N.eval x * P S x at hh
  rw [hh,h₅,h₆,mul_zpow,Pi.mul_apply,Pi.div_apply,← mul_assoc]

end Speissegger.Singular
