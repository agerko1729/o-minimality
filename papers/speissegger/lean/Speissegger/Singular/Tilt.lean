module

public import Speissegger.Terminal.Motion
public import Speissegger.Singular.Basic

@[expose] public section

/-!
# Removing a rational limiting slope once

In the sheared log-state the slope tends to zero. A nearer
centre for the clock preserves that zero limit.
-/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare Terminal

variable {S : Scalar.System} {U : Generic S.Index}

theorem slope_nearer (D : State U) {C B : Clock U} (hn : B.nearer C.center)
    (ht : Tendsto (logarithmicSlope S D C) U.tested (𝓝 0)) :
    Tendsto (logarithmicSlope S D B) U.tested (𝓝 0) := by
  obtain ⟨l,hl⟩ := (Factor.expr C.expr_offset).divided (Factor.expr B.expr_offset)
    (hn.filter_mono U.line_le)
  have hh := (hl.tendsto.comp U.from_base).mul ht
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [U.from_base.eventually C.valid] with x hx
  dsimp [logarithmicSlope]
  rw [← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ hx]

theorem tilt (H : Regular S U) (D : State U) (C : Clock U) (q : ℚ)
    (ht : Tendsto (logarithmicSlope S D C) U.tested (𝓝 (q:ℝ))) :
    ∃ (W : State U) (r : RealAt S.Index), Factor U r ∧
      (∀ᶠ x in U.tested, D.z x = r (project x) * W.z x) ∧
      Tendsto (logarithmicSlope S W C) U.tested (𝓝 0) := by
  let R : Base.Radius S.Index := ⟨fun _ => 1,q,fun _ => zero_le_one⟩
  let r := C.scale R
  have hr : Factor U r := Factor.expr (C.scaled R)
  have hn : ∀ᶠ t in U.base, r t ≠ 0 := by
    filter_upwards [C.positive] with t h
    exact ((R.eval_pos_iff _ h).mpr zero_lt_one).ne'
  let W := D.scale hr hn
  have he := scale_back D hr hn
  refine ⟨W,r,hr,he,?_⟩
  have hl := ht.sub_const (q:ℝ)
  rw [sub_self] at hl
  refine hl.congr' ?_
  filter_upwards [U.from_base.eventually (C.rate R),he,D.scale_speed hr hn,
    H.nz,U.from_base.eventually hn,W.nonzero,D.log_deriv,W.log_deriv]
    with x hd h₁ h₂ hp hu hw h₃ h₄
  change C.offset (project x) * dx r (project x) = (q:ℝ) * r (project x) at hd
  unfold logarithmicSlope
  rw [h₃.2,h₄.2,h₂,h₁]
  change C.offset (project x) * (speed D.z x (S.V x.1 x.2) / (r (project x) * W.z x)) /
    (S.V x.1 x.2).1 - (q:ℝ) = C.offset (project x) *
    ((speed D.z x (S.V x.1 x.2) - dx r (project x) * (S.V x.1 x.2).1 * W.z x) /
      r (project x) / W.z x) / (S.V x.1 x.2).1
  field_simp
  linear_combination (S.V x.1 x.2).1 * W.z x * hd

end Speissegger.Singular
