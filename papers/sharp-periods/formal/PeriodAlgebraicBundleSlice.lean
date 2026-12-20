module

public import PeriodAlgebraicBundleSlice.Punctured

@[expose] public section

/-! # Generic affine comparison by projection to a line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet
def Claims := ∀ (R I : Type) [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R (Option I)),
  (∃ (p : Polynomial ℂ) (A : Family (X.away (Forms.poly X.frame p))), A.p = p ∧ Fibration A) ∧
  ∀ (B : Family X) (E : Emb R), Fibration B → FiberTheorem B → Compared E X
theorem verified : Claims := fun _ _ _ _ _ X => ⟨exists_fibration X,fun B E => punctured B E⟩

end SharpPeriods.AlgebraicBundleSlice
