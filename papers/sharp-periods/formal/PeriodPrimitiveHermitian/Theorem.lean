module

public import PeriodPrimitiveHermitian.Structure

@[expose] public section

/-!
# Uniqueness of the rational polarized structure on a primitive space
-/

noncomputable section

namespace SharpPeriods.PrimitiveHermitian

open Function Set Module
open Hodge.Decomposition (HodgeStructure)
open RationalHodge (conjugate fractions)
open scoped Classical ComplexOrder
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {n : ℕ}
   (Q : V →ₗ⋆[ℂ] Dual ℂ V) (bar : V →ₗ⋆[ℂ] V) (H : Fin (n+1) → Submodule ℂ V)


def Realizes (L : Set V) (z : HodgeStructure V n) :=
  z.conjugate=bar ∧ z.form=Q ∧ z.H=H ∧ ∀ x∈L,∀ y∈L,∃ a:ℚ,z.B x y=(a:ℂ)

theorem unique {Z Z' : HodgeStructure V n} (c : Z.conjugate=Z'.conjugate)
    (q : Z.form=Z'.form) (t : Z.H=Z'.H) : Z=Z' := by
  have e : Z.B=Z'.B := by
    ext x y
    have u := congrArg (fun f : V →ₗ⋆[ℂ] Dual ℂ V => f (Z.conjugate x) y) q
    rw [Z.apply,Z.invol,Z'.apply,c,Z'.invol] at u
    exact mul_left_cancel₀ (pow_ne_zero _ Complex.I_ne_zero) u
  cases Z
  cases Z'
  cases c
  cases t
  cases e
  rfl

theorem canonical (p : Data Q bar H L) : ∃! z,Realizes Q bar H L z :=
  ⟨p.result,⟨rfl,p.equation,rfl,values Q bar p.real p.rational⟩,
    fun _ a => unique a.1 (a.2.1.trans p.equation.symm) a.2.2.1⟩

def Claims : Prop := ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {n : ℕ}
   (Q : V →ₗ⋆[ℂ] Dual ℂ V) (bar : V →ₗ⋆[ℂ] V) (H : Fin (n+1) → Submodule ℂ V),
   Data Q bar H L → ∃! z,Realizes Q bar H L z

theorem verified : Claims := @canonical


end SharpPeriods.PrimitiveHermitian
