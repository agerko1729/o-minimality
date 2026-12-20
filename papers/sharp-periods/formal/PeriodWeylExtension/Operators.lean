module

public import PeriodSpecializationCenter

@[expose] public section

/-!
# Polynomial variables with coefficients in a vector space
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylExtension

open SpecializationCenter AlgebraicBundleGrowth

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}

open Finsupp (single lsingle)
open Tower (bracket)

abbrev Coeff (M : Type) [Zero M] := ℕ →₀ M

/-- Apply a linear operator to every coefficient of a polynomial. -/
def applyCoeff (a : Module.End K M) : Module.End K (Coeff M) :=
  Finsupp.lsum K fun j => (lsingle j).comp a

@[simp] theorem applyCoeff_single (a : Module.End K M) (j : ℕ) (v : M) :
    applyCoeff a (single j v) = single j (a v) := Finsupp.lsum_single ..

def lift : Module.End K M →ₐ[K] Module.End K (Coeff M) where
  toFun := applyCoeff
  map_zero' := Finsupp.lhom_ext fun _ _ => by simp
  map_one' := Finsupp.lhom_ext fun _ _ => by simp
  map_add' a b := Finsupp.lhom_ext fun _ _ => by simp
  map_mul' a b := Finsupp.lhom_ext fun _ _ => by simp [Module.End.mul_apply]
  commutes' a := Finsupp.lhom_ext fun _ _ => by simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem lift_single (a : Module.End K M) (j : ℕ) (v : M) :
    lift a (single j v) = single j (a v) := applyCoeff_single ..

variable (K M)

def up : Module.End K (Coeff M) := Finsupp.lsum K fun j => lsingle (j + 1)

def down : Module.End K (Coeff M) := Finsupp.lsum K fun j => (j : K) • lsingle (j - 1)

variable {M}

@[simp] theorem up_single (j : ℕ) (v : M) : up K M (single j v) = single (j + 1) v :=
  Finsupp.lsum_single ..

@[simp] theorem down_single (j : ℕ) (v : M) : down K M (single j v) = (j : K) • single (j - 1) v :=
  Finsupp.lsum_single ..

variable {K}

theorem up_commutes (a : Module.End K M) : Commute (up K M) (lift a) :=
  Finsupp.lhom_ext fun _ _ => by simp [Module.End.mul_apply]

theorem down_commutes (a : Module.End K M) : Commute (down K M) (lift a) :=
  Finsupp.lhom_ext fun _ _ => by simp [Module.End.mul_apply]

theorem bracket_eq : bracket (down K M) (up K M) = 1 := by
  change down K M * up K M - up K M * down K M = 1
  refine Finsupp.lhom_ext fun j v => ?_
  cases j <;> simp [Module.End.mul_apply,add_smul]

end SharpPeriods.WeylExtension
