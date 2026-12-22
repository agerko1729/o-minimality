module

public import Speissegger.Scalar.Simple
public import Speissegger.Scalar.Slope

@[expose] public section

/-!
# Endpoint rules for planar analytic families on the square

The parameter type may be arbitrary. The hypotheses on the coordinates
and scalar motion are in `LocalFrame`, `SimpleChart` and `Sheet`.
These theorems concern charts in the indicated forms. Establishing
those forms and resolving a resonant slope are separate steps.
-/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Scalar

def EndpointRules : Prop :=
  ∀ (S : System) (U : Generic S.Index),
    (∀ (t z : Reading S) (b : Bool), LocalFrame S U t z b →
      (∀ᶠ x in U.tested, speed z x (S.V x.1 x.2) = 0) → covered S U) ∧
    (∀ A : SimpleChart S U,
      A.f ((A.point,0),A.y) ≠ 0 ∨ Root.slope A.f ((A.point,0),A.y) ≠ 0 → covered S U) ∧
    (∀ A : Sheet S U, covered S U ∨
      A.l = 0 ∧ A.k = 0 ∧ ∃ q : ℚ, q ≠ 0 ∧ Tendsto A.ratio U.tested (𝓝 (q:ℝ)) ∧
        ∃ i, A.r i ≠ 0 ∧ A.r i + A.β i*q = 0)

theorem endpoint_rules : EndpointRules :=
  fun _ _ => ⟨fun _ _ _ H => H.stationary,fun A => A.covered,fun A => A.or_resonance⟩

end Speissegger.Scalar
