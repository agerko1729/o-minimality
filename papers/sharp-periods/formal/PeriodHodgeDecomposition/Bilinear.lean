module

public import PeriodHodgeDecomposition.Pure

@[expose] public section

/-!
# From real bilinear polarizations to Hermitian forms on the Hodge summands
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n d : ℕ}

/-- The type of the ith summand is (a+i,a+n−i) for a common
integer shift a. The sign convention absorbs any constant
weight-dependent sign into the bilinear polarization. -/
structure HodgeStructure (V : Type*) [AddCommGroup V] [Module ℂ V] (n : ℕ) where
  conjugate : V →ₛₗ[starRingEnd ℂ] V
  invol : Involutive conjugate
  B : V →ₗ[ℂ] Module.Dual ℂ V
  real : ∀ x y, star (B x y) = B (conjugate x) (conjugate y)
  symmetric : ∀ x y, B x y = (-1:ℂ)^n * B y x
  H : Fin (n+1) → Submodule ℂ V
  spans : ⨆ i, H i = ⊤
  conjugation : ∀ i, ∀ x ∈ H i, conjugate x ∈ H i.rev
  pairs : ∀ i j, i.rev ≠ j → ∀ x ∈ H i, ∀ y ∈ H j, B x y = 0
  positive : ∀ i, ∀ x ∈ H i, x ≠ 0 → 0 < Complex.I ^ (2*(i.val:ℤ) - n) * B x (conjugate x)

namespace HodgeStructure
variable (S : HodgeStructure V n)

def form : V →ₛₗ[starRingEnd ℂ] Module.Dual ℂ V := Complex.I^n • S.B.comp S.conjugate

theorem apply (x y : V) : S.form x y = Complex.I^n * S.B (S.conjugate x) y := rfl

theorem herm (x y : V) : star (S.form x y) = S.form y x := by
  rw [S.apply,S.apply,star_mul,S.real,star_pow,Complex.star_def,Complex.conj_I,S.invol,
    S.symmetric x (S.conjugate y)]
  rw [mul_right_comm,← mul_pow,neg_one_mul,neg_neg]

theorem phase (p n : ℕ) : Complex.I ^ (2*(p:ℤ) - n) =
    (parity p : ℂ) * (Complex.I^n * (-1:ℂ)^n) := by
  rw [zpow_sub₀ Complex.I_ne_zero,_root_.zpow_mul,zpow_ofNat,zpow_natCast,zpow_natCast,Complex.I_sq,
    div_eq_mul_inv,← inv_pow,Complex.inv_I,← mul_pow]
  simp [parity]

def pure : Pure V n where
  Q := S.form
  herm := S.herm
  H := S.H
  spans := S.spans
  orthogonal i j e x hx y hy := by
    rw [S.apply,S.pairs i.rev j (by simpa using e) _ (S.conjugation i x hx) y hy,mul_zero]
  sign i x hx hn := by
    rw [S.apply,S.symmetric (S.conjugate x) x,← mul_assoc (Complex.I^n),← mul_assoc,← phase]
    exact S.positive i x hx hn

end HodgeStructure

end SharpPeriods.Hodge.Decomposition
