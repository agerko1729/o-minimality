module

public import PeriodPrimitiveHermitian.Reality

@[expose] public section

/-!
# Assembling a rational Hodge structure with prescribed types and sesquilinear form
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


structure Data (L : Set V) : Prop where
  spans : Submodule.span ℂ L=⊤
  real : RationalHodge.Fixes L bar
  rational : Phase Q n L
  invol : Involutive bar
  sum : (⨆ i,H i)=⊤
  swap : ∀ i,MapsTo bar (H i) (H i.rev)
  sign : Sign Q H
  pair : Orthogonal Q H

variable {Q bar H}
namespace Data
variable (h : Data Q bar H L)
include h
theorem bilinear_real (x y : V) : star (bilinear Q bar n x y)=bilinear Q bar n (bar x) (bar y) :=
  reality bar _ h.spans h.real (values Q bar h.real h.rational) x y
theorem bilinear_symm (x y : V) : bilinear Q bar n x y=(-1)^n * bilinear Q bar n y x :=
  symmetry Q bar h.invol (herm Q H h.sign h.pair h.sum) h.bilinear_real x y
theorem equals (x y : V) : Complex.I^n * bilinear Q bar n (bar x) y=Q x y := by
  rw [evaluates,h.invol,← mul_assoc,mul_comm (Complex.I^n),cancel,one_mul]
theorem signs (i : Fin (n+1)) (x : V) (v : x∈H i) (w : x≠0) :
    0<Complex.I^(2*(i.val:ℤ)-n) * bilinear Q bar n x (bar x) := by
  have b := h.sign i x v w
  rw [Complex.real_smul,← h.equals x x,h.bilinear_symm (bar x) x,← mul_assoc (Complex.I^n),← mul_assoc] at b
  rw [HodgeStructure.phase]
  exact b

def result : HodgeStructure V n where
  conjugate := bar
  invol := h.invol
  B := bilinear Q bar n
  real := h.bilinear_real
  symmetric := h.bilinear_symm
  H := H
  spans := h.sum
  conjugation i _ v := h.swap i v
  pairs i j e x hx y hy := by rw [evaluates,h.pair _ _ e _ (h.swap i hx) _ hy,mul_zero]
  positive := h.signs

theorem equation : h.result.form=Q := by
  ext x y
  exact h.equals x y
end Data


end SharpPeriods.PrimitiveHermitian
