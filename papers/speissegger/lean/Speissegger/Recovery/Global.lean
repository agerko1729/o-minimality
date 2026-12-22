module

public import Speissegger.Recovery.Cover
public import DulacOmin.Theorems

@[expose] public section

/-! # Recovering monotone passage from written rules -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {K : Set (A × Plane)}

/-- Uniform definability for a family with globally analytic phase fibres.
No hypothesis on continuity in the parameters is imposed. -/
theorem global_square (S : Scalar.System)
    (h : ∀ U : Scene.Generic S.Index, Scalar.covered S U)
    (hdir : PresentedDirections S) (pid : S.Index → A)
    (heq : ∀ a, (fun y => V (pid a,y)) = S.V a)
    (hv : DefMap sourceAtoms univ V) (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ)
    (hk : Definable sourceAtoms K) (hsub : K ⊆ {z | z.2 ∈ Metric.ball 0 1})
    (hi : ∀ a z, (a,z) ∈ K → (V (a,z)).1 ≠ 0 → ∃ b, pid b = a) :
    Definable sourceAtoms (Cone.mono V K (ContinuousLinearMap.fst ℝ ℝ ℝ)) := by
  have hf : Monotone.FamilyComponents sourceAtoms := by
    intro X _ _ _ F hF
    exact family_components source_tests hF
  have hd : Monotone.DifferentiableChoice sourceAtoms := by
    intro X _ _ _ F hF hf
    exact differentiable_choice source_tests hF hf
  have hc : ComponentTheorem sourceAtoms := component_theorem source_tests
  obtain ⟨P,H,hH⟩ := written_partition S (fun U =>
    h U (defAtoms sourceAtoms) (supply_definable source_supply))
  obtain ⟨D,hD⟩ := partition_covers hc hv ha H hH hdir pid heq hsub hi
  exact Monotone.runs_definable D _ K hv ha hk hf hd hc hD

end Speissegger.Recovery
