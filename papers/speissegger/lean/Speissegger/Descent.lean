module

public import Speissegger.Descent.Outcome
public import Speissegger.Terminal.Simple
public import Speissegger.Terminal.Signed

/-! # Scalar coverage for an active regular analytic kernel -/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior Hilbert16.Interior.Scene
open Speissegger.Prepare Speissegger.Terminal
namespace Speissegger.Descent

variable {S : Scalar.System} {U : Generic S.Index} {y : ℝ} {G : RealAt S.Index}


theorem Outcome.covered (h : Outcome S U) (H : Terminal.Regular S U) : Scalar.covered S U := by
  rcases h with ⟨T,ht⟩ | ⟨D,G,A,j,hg,ha,hj,hi⟩
  · exact H.simple T.D T.A.bounded T.gain T.A.analytic T.limit T.identity ht
  rcases H.logarithmic_int D A.bounded hg j A.hc A.n A.small A.analytic ha hi (fun _ => 0)
    with h | ⟨he,_⟩
  · exact h
  exact (hj he).elim

theorem regular (H : Terminal.Regular S U) (D : Terminal.State U) (A : Kernel U y)
    (hG : Factor U G) (hl : Tendsto D.z U.tested (𝓝 y))
    (hi : ∀ᶠ x in U.tested, speed D.z x (S.V x.1 x.2) =
      G (project x) * A.eval D.z x * (S.V x.1 x.2).1) (ha : A.active) :
    Scalar.covered S U := by
  let T : Equation S U := ⟨D,y,A,G,hG,fun _ => 0,hl,hi⟩
  exact (T.resolve ha).covered H

end Speissegger.Descent
