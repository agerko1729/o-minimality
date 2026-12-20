module

public import PeriodHodgeSystem.Germs
public import PeriodHodgeSystem.Change

@[expose] public section

/-!
# Testing Griffiths transversality in one flat basis
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

open scoped Matrix.Norms.Operator

variable {d j : ℕ} {S : ℕ → ℂ → Vec d → Prop} {z : ℂ} {T : Mat d}

theorem HolomorphicStep.change (h : HolomorphicStep S j z) (ht : IsUnit T) :
    HolomorphicStep (fun k w v => S k w (T *ᵥ v)) j z := by
  obtain ⟨R, hr, he, hd⟩ := h
  let P := fun w => back T (R w)
  have hp : AnalyticAt ℂ P z := (analyticAt_const.mul hr).mul analyticAt_const
  refine ⟨P, hp, ?_, ?_⟩
  · filter_upwards [he] with w hw
    have e : T * P w = R w * T := back_mul ht _
    refine ⟨ht.mul_left_cancel ?_, fun v => (back_fix ht _ v).trans (hw.2 _)⟩
    rw [← mul_assoc, e, mul_assoc, e, ← mul_assoc, hw.1]
  · have q : deriv P z = back T (deriv R z) :=
      ((hr.differentiableAt.hasDerivAt.const_mul T⁻¹).mul_const T).deriv
    intro v
    rw [q, mulVec_mulVec, back_mul ht, ← mulVec_mulVec]
    exact hd _

variable {X : Type*} [TopologicalSpace X] {V : X → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] {l r : ℕ} {M : Mat r}

/-- Changing local lifts of the same quotient basis by horizontal
sections of lower weight leaves the analytic subspaces unchanged. -/
theorem flat_transition {A : Germs V} {L : ∀ x, Submodule ℂ (V x)}
    (h : Parallel A (fun x v => v ∈ L x)) {x : X}
    {B C : Vec d →ₗ[ℂ] (∀ x, V x)} (hb : ∀ a, B a ∈ A x) (hc : ∀ a, C a ∈ A x)
    (he : ∀ a, B a x - C (T *ᵥ a) x ∈ L x) :
    ∀ᶠ y in 𝓝 x, ∀ a, B a y - C (T *ᵥ a) y ∈ L y := by
  let D := B - C.comp (endo T)
  have hd (v) : D v ∈ A x := (A x).sub_mem (hb _) (hc _)
  let e := Pi.basisFun ℂ (Fin d)
  have k (i) := h x _ (hd (e i))
  filter_upwards [eventually_all.mpr k] with y hy
  have g : ⊤ ≤ (L y).comap ((LinearMap.proj y).comp D) := by
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (hy i).mpr (he _)
  exact fun a => g (Submodule.mem_top (x := a))

end SharpPeriods.Hodge
