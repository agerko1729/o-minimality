module

public import PeriodAlgebraicBundleGrowth.Generic

@[expose] public section

/-! # Holonomic growth, generic rank and one-coordinate direct image -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth

open Tower
variable (K : Type) [Field K] [CharZero K] (n : ℕ) (M : Type) [AddCommGroup M] [Module K M]

structure Conclusions (P : Weyl K n M) : Prop where
  bernstein : ∀ V : Tower K M, V.Acts P.action → V.F 0 ≠ ⊥ → ∀ k, (k+1)^n ≤ V.size (4*n*k)
  length : P.Holonomic → ∃ l, P.LengthLE l
  generation : P.Holonomic → ∀ S, P.Stable S → ∃ T : Submodule K M, T.FG ∧ P.hull T = S
  submodule : P.Holonomic → ∀ S (h : P.Stable S), (P.submodule S h).Holonomic
  quotient : P.Holonomic → ∀ S (h : P.Stable S), (P.quotient S h).Holonomic

theorem conclusions (P : Weyl K n M) : Conclusions K n M P where
  bernstein V := P.lower V
  length h := h.length
  generation h _ e := h.fg e
  submodule h _ e := h.submodule _ e
  quotient h _ e := h.quotient _ e

structure Claims : Prop where
  weyl : ∀ (K : Type) [Field K] [CharZero K] n (M : Type) [AddCommGroup M] [Module K M]
    (P : Weyl K n M), Conclusions K n M P
  projection : ∀ (K : Type) [Field K] [CharZero K] n (M : Type) [AddCommGroup M] [Module K M]
    (P : Weyl K (n+1) M), P.Holonomic → P.kernel.Holonomic ∧ P.cokernel.Holonomic
  affine : ∀ (R M : Type) [CommRing R] [Algebra ℂ R] [Nontrivial R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M] [Module.Finite R M]
    (F : FormalConnection.Flat R M) (n : ℕ) (u : Fin n → R) (d : Fin n → Derivation ℂ R R)
    (c : Variation.Coordinates u d), (Affine.action F c).Holonomic
  generic : ∀ (R M : Type) [CommRing R] [Algebra ℂ R] [Nontrivial R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M] (F : FormalConnection.Flat R M)
    (n : ℕ) (u : Fin n → R) (d : Fin n → Derivation ℂ R R) (c : Variation.Coordinates u d)
    (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] (N : Type) [AddCommGroup N] [Module R N] [Module L N]
    [IsScalarTower R L N] (f : M →ₗ[R] N) [IsLocalizedModule (nonZeroDivisors R) f],
    (Affine.action F c).Holonomic → Module.Finite L N

theorem verified : Claims where
  weyl K _ _ n M _ _ P := conclusions K n M P
  projection _ _ _ _ _ _ _ _ h := ⟨h.kernel,h.cokernel⟩
  affine _ _ _ _ _ _ _ _ _ _ _ F _ _ _ c := Affine.holonomic F c
  generic _ _ _ _ _ _ _ _ _ _ F _ _ _ c L _ _ _ _ _ _ _ _ f _ h := Affine.generic F c L f h

end SharpPeriods.AlgebraicBundleGrowth
