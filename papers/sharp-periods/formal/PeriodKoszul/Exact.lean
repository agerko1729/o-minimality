module

public import PeriodKoszul.Vanishing
public import PeriodKoszul.Formal
public import PeriodKoszul.Tower

@[expose] public section

/-!
# Čech acyclicity of completed sections on every finite principal cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Koszul

open scoped BigOperators

open Finset Finset

variable {ι R : Type*} [LinearOrder ι] [Fintype ι] [CommRing R] (I : Ideal R)
  (M : Type*) [AddCommGroup M] [Module R M] (p : ι → R)

theorem completed_square (w : Formal I M p) : completed I M p (completed I M p w) = 0 := by
  apply layers_ext I M p
  intro n
  rw [completed_layer,completed_layer,boundary_square,map_zero]

/-- It suffices to cover the closed subscheme defined by the ideal.
Neither Noetherianity nor finite generation of the coefficients is needed. -/
theorem completed_affine (h : Ideal.span (Set.range p) ⊔ I = ⊤) :
    (completed I M p).ker = (completed I M p).range := by
  refine le_antisymm ?_ ?_
  · intro v hv
    change completed I M p v = 0 at hv
    have hz (n : ℕ) : boundary _ p (layers I M p n v) = 0 := by rw [← completed_layer,hv,map_zero]
    obtain ⟨x,hx,he⟩ := compatible (fun n => boundary (Modulo (I^n) M) p)
      (fun n => push p (Away.step I M n))
      (fun n => thickening p I h n (annihilates (I^n)))
      (fun n => push_surj p _ (Away.step_surj I M n)) (fun n => push_commutes p _)
      (fun n => layers I M p n v) hz (layers_step I M p v)
    obtain ⟨y,hy⟩ := layers_glue I M p x he
    exact ⟨y,layers_ext I M p fun n => by rw [completed_layer,hy,hx]⟩
  · rintro _ ⟨w,rfl⟩
    exact completed_square I M p w

end SharpPeriods.Koszul
