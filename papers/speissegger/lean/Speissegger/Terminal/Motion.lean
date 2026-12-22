module

public import Speissegger.Terminal.Change

@[expose] public section

/-! # Clock and state derivatives on the generic tested loci -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal

variable {S : Scalar.System} {U : Generic S.Index} (H : Regular S U) (D : State U)

theorem clock_nonempty (U : Generic S.Index) : Nonempty (Clock U) := by
  obtain ⟨C,_⟩ := Scheme.raw (fun _ : Unit => (RealExpr.const U 1).expr.control) (fun _ => 0)
  exact ⟨C⟩

include H in
theorem Regular.stationary (hs : ∀ᶠ x in U.tested, speed D.z x (S.V x.1 x.2) = 0) :
    Scalar.covered S U := by
  obtain ⟨C⟩ := clock_nonempty U
  obtain ⟨_,F,_⟩ := H.frame D C
  exact F.stationary hs

include H in
theorem Regular.stationary_log (hs : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) = 0) :
    Scalar.covered S U := by
  obtain ⟨C⟩ := clock_nonempty U
  obtain ⟨_,_,F⟩ := H.frame D C
  exact F.stationary hs

theorem euler_time (C : Clock U) :
    ∀ᶠ x in U.tested, (S.V x.1 x.2).1 = C.offset (project x)*speed C.log x (S.V x.1 x.2) := by
  filter_upwards [C.log_deriv,U.from_base.eventually C.valid] with x hd hn
  rw [hd.2,mul_div_cancel₀ _ hn]

/-- Derivative of the log-state with respect to the log-clock. -/
def logarithmicSlope (S : Scalar.System) {U : Generic S.Index} (D : State U) (C : Clock U)
    (x : Point S.Index) :=
  C.offset (project x)*speed D.v x (S.V x.1 x.2) / (S.V x.1 x.2).1

include H in
theorem Regular.slope_eq (C : Clock U) {f : Point S.Index → ℝ}
    (hs : ∀ᶠ x in U.tested, speed D.v x (S.V x.1 x.2) = f x * speed C.log x (S.V x.1 x.2)) :
    f =ᶠ[U.tested] logarithmicSlope S D C := by
  filter_upwards [hs,euler_time (S := S) C,H.nz] with x hs he hn
  unfold logarithmicSlope
  rw [hs,mul_left_comm,← he,mul_div_cancel_right₀ _ hn]

end Speissegger.Terminal
