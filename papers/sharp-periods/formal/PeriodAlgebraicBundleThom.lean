module

public import PeriodAlgebraicBundleThom.Theorem

@[expose] public section

/-! # Comparison across a coordinate fiber -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleThom

open AlgebraicBundleLine AlgebraicBundleLog AlgebraicBundleSheet AlgebraicBundleStokes
open scoped AffineRings
def Claims := ∀ (R I : Type) [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R (Option I))
    (a : ℂ) (E : Emb R),
  (∀ (T : Tube.Chart (tubeMap X a)) (v : (fiber X a).H),
    (center X E a).h ((context E T).thom.symm ((push (X := X) (a := a) E).h ((P X a).gysin v))) =
      residue • (atCenter (X := X) (a := a)).h v) ∧
  (Compared (embedFiber X a) (X.fiber a) → Compared (punctured X a) (Y X a) → Compared E X)
theorem verified : Claims := fun _ _ _ _ _ _ _ E => ⟨computes E, reinsert E⟩

end SharpPeriods.AlgebraicBundleThom
