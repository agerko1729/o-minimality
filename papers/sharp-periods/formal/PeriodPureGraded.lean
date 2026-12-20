module

public import PeriodPureGraded.Dimensions

@[expose] public section

/-! # Canonical comparison and dimension formulas for strict filtered complexes -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration

open PureForms
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

structure Rows {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (hs : (filtration S).Strict) : Prop where
  reads : ∀ n : ℕ,∀ x : cycles (filtration S) k n,
    comparison S k n hs (leading _ k n x) = project S k n (forget _ k n x)
  finite : (∀ n,FiniteDimensional ℂ (Horizontal S k n)) → FiniteDimensional ℂ (S.H k)
  step : ∀ [FiniteDimensional ℂ (S.H k)] (n : ℕ),
    Module.finrank ℂ (F S k n) = Module.finrank ℂ (Horizontal S k n) + Module.finrank ℂ (F S k ((n:ℤ)+1))
  rank : ∀ [FiniteDimensional ℂ (S.H k)],
    Module.finrank ℂ (S.H k) = ∑ n ∈ Finset.range (k+1),Module.finrank ℂ (Horizontal S k n)

structure Claims : Prop where
  edge : ∀ {C : System} {P : Grade C} (F : Filtration P) (hs : F.Strict)
    (k : ℕ) (p : ℤ) (x : cycles F k p),iso F k p hs (leading F k p x) = edge F k p x
  rows : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (hs : (filtration S).Strict),Rows S k hs

theorem verified : Claims where
  edge F hs k p x := iso_eq F k p hs x
  rows S k hs := ⟨fun n => on_cycle S k n hs,from_rows S k hs,
    fun [_] n => contribution S k n hs,fun [_] => total S k hs⟩

end SharpPeriods.PureGraded
