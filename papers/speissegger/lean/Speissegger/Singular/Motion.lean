module

public import Speissegger.Singular.Basic
public import Speissegger.Prepare.Derivative

@[expose] public section

/-!
# Velocity corrections for affine coordinates

The log-velocity after any base dilation, multiplied by the
original state, is still an analytic family in that original state.
This permits repeating the numerator comparison after a shear.
-/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare Terminal

variable (S : Scalar.System) {U : Generic S.Index}

abbrev P (x : Point S.Index) : ℝ := (S.V x.1 x.2).1
abbrev Q (x : Point S.Index) : ℝ := (S.V x.1 x.2).2
abbrev dot (v : Point S.Index → ℝ) (x : Point S.Index) := speed v x (S.V x.1 x.2)

variable {S}

theorem regular_motion (H : Regular S U) (D : State U) {y : ℝ}
    (h : Family U D.z y (Q S / P S)) : Family U D.z y (dot S D.z / P S) := by
  have hh := (h.sub ((Family.base D.hb.derivative).add
    ((Family.base D.hR.derivative).mul Family.coordinate))).mul (Family.base D.hR.inv)
  refine hh.congr ?_
  filter_upwards [D.differential,U.from_base.eventually D.nz,H.nz] with x hd hr hp
  change (Q S x / P S x -
    (dx D.b (project x) + dx D.R (project x)*D.z x)) * (D.R (project x))⁻¹ =
    speed D.z x (S.V x.1 x.2) / P S x
  rw [hd.2]
  unfold P Q
  field_simp

theorem Annulus.motion (A : Annulus U (P S) (Q S)) (W : State U) {r : RealAt S.Index}
    (hr : Factor U r) (he : ∀ᶠ x in U.tested, A.D.z x = r (project x)*W.z x) :
    Family U A.D.z 0 (fun x => A.D.z x * dot S W.v x) := by
  have hp := A.horizontal
  have h₁ := (A.vertical.sub (hp.mul (Family.base W.hb.derivative))).mul
    (Family.base (hr.div W.hR))
  have h₂ := ((hp.mul Family.coordinate).mul (Family.base (W.hR.derivative.div W.hR)))
  refine (h₁.sub h₂).congr ?_
  filter_upwards [he,W.differential,W.log_deriv,U.from_base.eventually W.nz,W.nonzero]
    with x h hd hl hn hw
  change (Q S x - P S x * dx W.b (project x)) * (r (project x) / W.R (project x)) -
    P S x * A.D.z x * (dx W.R (project x) / W.R (project x)) =
    A.D.z x * speed W.v x (S.V x.1 x.2)
  rw [h,hl.2,hd.2]
  unfold P Q
  field_simp
  ring

/-- Cancel the horizontal factor and the extra state from the log derivative. -/
theorem power_quotient {p d g h a b w : ℝ} {j k : ℕ} (hp : p ≠ 0) (hw : w ≠ 0)
    (he : p = g * w ^ k * a) (hv : w * d = h * w ^ j * b) :
    d = (h / g) * w ^ ((j:ℤ)-(k:ℤ)-1) * (b/a) * p := by
  have hg : g ≠ 0 := by intro h; simp [h] at he; exact hp he
  have ha : a ≠ 0 := by intro h; simp [h] at he; exact hp he
  rw [he,zpow_sub₀ hw,zpow_sub₀ hw,zpow_natCast,zpow_natCast,zpow_one]
  field_simp
  linear_combination hv

end Speissegger.Singular
