module

public import PeriodRelativeBettiDegrees.Pair
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.Data.Finsupp.ToDFinsupp
public import Mathlib.Algebra.Category.ModuleCat.Products

@[expose] public section

/-!
# Finitely many path components and uniform eventual properties
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open Set CategoryTheory
open scoped Classical

variable (X : Type) [TopologicalSpace X]

theorem components (h : Module.Finite ℤ (IntegralChains.H X 0)) : Finite (ZerothHomotopy X) := by
  let f : IntegralChains.H X 0 ≃ₗ[ℤ] (ZerothHomotopy X →₀ ℤ) :=
    ((TopCat.singularHomology₀Iso (TopCat.of X) Z).trans
      (ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy X => Z))).toLinearEquiv.trans
        (finsuppLequivDFinsupp ℤ).symm
  let _ : Module.Finite ℤ (ZerothHomotopy X →₀ ℤ) := Module.Finite.equiv f
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ))

theorem finite_bound {ι : Type*} [Finite ι] (P : ι → ℕ → Prop)
    (h : ∀ i, ∃ n : ℕ, ∀ k ≥ n, P i k) : ∃ n : ℕ, ∀ i k, n ≤ k → P i k := by
  choose f hf using h
  obtain ⟨m,hm⟩ := (finite_range f).bddAbove
  exact ⟨m,fun i k hk => hf i k ((hm (mem_range_self i)).trans hk)⟩

theorem uniform (P : X → ℕ → Prop) [Finite (ZerothHomotopy X)] (h : ∀ x, ∃ n : ℕ, ∀ k ≥ n, P x k)
    (e : ∀ {x y}, Path x y → ∀ k, P x k → P y k) : ∃ n : ℕ, ∀ x k, n ≤ k → P x k := by
  choose a ha using (ZerothHomotopy.mk_surjective (X := X))
  obtain ⟨n,hn⟩ := finite_bound (fun j => P (a j)) (fun j => h (a j))
  refine ⟨n,fun x k hk => ?_⟩
  have he : Joined (a (ZerothHomotopy.mk x)) x := Quotient.exact (ha (ZerothHomotopy.mk x))
  exact e he.somePath k (hn _ k hk)

end SharpPeriods.RelativeBetti.Degrees
