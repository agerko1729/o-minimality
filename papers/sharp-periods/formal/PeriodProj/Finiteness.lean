module

public import PeriodProj.Overlaps
public import PeriodProj.Forms
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-!
# Coherent and relative differential cohomology of projective coordinate rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type} [LinearOrder ι] (A : Type) [CommRing A] {R : Type} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}
  [Fintype ι]

omit [LinearOrder ι] in
theorem chart_finite (S : Face ι) : Algebra.FiniteType A (chart A p S) := by
  let f (k : ι × ↥S.val) := ratio p S k.1 k.2.val k.2.prop
  refine Algebra.FiniteType.adjoin_of_finite ((Set.finite_range f).subset ?_)
  rintro _ ⟨i,j,h,rfl⟩
  exact ⟨(i,⟨j,h⟩),rfl⟩

abbrev FiniteForms {C : Face ι → Type} [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)]
    (X : Space A C) (n : ℕ) (h : X.Localized) := FiniteCech X _ (formModules X n h)

variable [IsNoetherianRing A]

/-- No smoothness, integrality or reducedness of the projective coordinate ring is required. -/
theorem projective_forms (n : ℕ) :
    FiniteForms A (atlas A p) n (localized A p) := by
  have : ∀ i, Algebra.FiniteType A (chart A p i) := chart_finite A p
  exact forms_cohomology (atlas A p) n (localized A p) (quotient A p)

variable {V : Face ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
  [∀ i, Module (chart A p i) (V i)] [∀ i, IsScalarTower A (chart A p i) (V i)]
  [∀ i, Module.Finite (chart A p i) (V i)]

theorem projective_modules (M : (atlas A p).Modules V) : Gauss.finiteCohomology M.cech :=
  M.finite (quotient A p)

end SharpPeriods.Proj
