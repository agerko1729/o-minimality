module

public import PeriodRelativeBetti.IntegerBasis
public import PeriodHodgeSystem.Lattice

@[expose] public section

/-!
# The integral cohomology lattice and the canonical evaluation of relative cycles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory Cycles.Transport Set Module

/-- Universal coefficients over the complex numbers identify cohomology
with the dual of singular homology. -/
abbrev Cohomology (P : TopPair.{0}) (n : ℕ) := Dual ℂ (H P n)

def lattice (P : TopPair.{0}) (n : ℕ) : Set (Cohomology P n) := Universal.integralDual (inc P n)

theorem full (P : TopPair.{0}) (n : ℕ) [Module.Finite ℤ (HZ P n)] : Hodge.Full (lattice P n) := by
  obtain ⟨r,b,hb⟩ := Universal.integral_basis (universal P n)
  let e : Hodge.Vec r ≃ₗ[ℂ] Cohomology P n := b.constr ℂ
  refine ⟨r,e,Set.ext fun a => ?_⟩
  rw [lattice,hb]
  constructor
  · intro h
    choose z hz using h
    refine ⟨z,b.ext fun i => ?_⟩
    exact (b.constr_basis ℂ _ i).trans (hz i)
  · rintro ⟨z,rfl⟩ i
    exact ⟨z i,(b.constr_basis ℂ (Hodge.intVector z) i).symm⟩

theorem finite (P : TopPair.{0}) (n : ℕ) [Module.Finite ℤ (HZ P n)] : FiniteDimensional ℂ (H P n) :=
  Universal.finite (universal P n)

def cycles (P : TopPair.{0}) (n : ℕ) [FiniteDimensional ℂ (H P n)] :
    H P n ≃ₗ[ℂ] Dual ℂ (Cohomology P n) := evalEquiv ℂ (H P n)

theorem evaluation (P : TopPair.{0}) (n : ℕ) [FiniteDimensional ℂ (H P n)]
    (x : H P n) (a : Cohomology P n) : cycles P n x a = a x := rfl

variable {P Q : TopPair.{0}} (n : ℕ)

def pull (f : P ⟶ Q) : Cohomology Q n →ₗ[ℂ] Cohomology P n := ((singular n).map f).hom.dualMap

theorem integral_pull (f : P ⟶ Q) {a : Cohomology Q n} (ha : a ∈ lattice Q n) : pull n f a ∈ lattice P n := by
  intro x
  obtain ⟨u,hu⟩ := ha ((integral n).map f x)
  rw [inc_natural] at hu
  exact ⟨u,hu⟩

def forward (e : P ≅ Q) : H P n ≃ₗ[ℂ] H Q n := ((singular n).mapIso e).toLinearEquiv

def backward (e : P ≅ Q) : Cohomology Q n ≃ₗ[ℂ] Cohomology P n := (forward n e).dualMap

theorem lattice_iff (e : P ≅ Q) (a : Cohomology Q n) : backward n e a ∈ lattice P n ↔ a ∈ lattice Q n := by
  refine ⟨fun h => ?_,fun h => integral_pull n e.hom h⟩
  have ht : (backward n e).symm (backward n e a) ∈ lattice Q n := integral_pull n e.inv h
  rwa [LinearEquiv.symm_apply_apply] at ht

end SharpPeriods.RelativeBetti
