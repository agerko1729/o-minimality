module

public import Speissegger.Singular.Dominant

@[expose] public section

/-! # Preparing the numerator without moving the state centre -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare Terminal

variable {α : Type} {U : Generic α} {f : Point α → ℝ}

theorem numerator (D : State U) (hz : Tendsto D.z U.tested (𝓝 0))
    (hf : Family U D.z 0 f) :
    f =ᶠ[U.tested] 0 ∨ OnScale U D.z ∨
      ∃ (g : RealAt α) (j : ℕ) (M : Mixed U D.z), Factor U g ∧ M.value ≠ 0 ∧
        ∀ᶠ x in U.tested, f x = g (project x) * D.z x ^ j * M.eval x := by
  obtain ⟨r,A,hr,he⟩ := hf
  obtain ⟨T⟩ := finiteTaylor A.analytic
  let a := T.coeff ∘ A.β
  have ha (i) : Factor U (fun t => a t i) := ((A.bounded.comp T.coeffAnalytic).component i).factor
  rcases split_terms ha D.track hz D.nonzero with h | ⟨j,h⟩ | h
  · left
    filter_upwards [he,(A.inputs hz).eventually T.identity,U.from_base.eventually h] with x hx he hh
    change T.coeff (A.β (project x)) = 0 at hh
    simp [hx,Kernel.eval,he,hh]
  · right; right
    refine ⟨_,j.val,residual A T j h hz D.nonzero,hr.mul (ha j),?_,?_⟩
    · rw [residual_value]
      exact one_ne_zero
    filter_upwards [he,residual_eval A T j h hz D.nonzero] with x e k
    simp only [e,k,Pi.mul_apply,term,a,Function.comp_apply,mul_assoc]
  exact .inr (.inl h)

end Speissegger.Singular
