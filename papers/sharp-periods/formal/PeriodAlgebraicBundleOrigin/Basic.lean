module

public import PeriodAlgebraicBundlePeriod

@[expose] public section

/-! # Replacing an affine diagram class by a generically smooth one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundlePeriod
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) {k : ℕ} (w : S.H k)
structure Origin where
  b : K
  ne : b≠0
  shape : Diagram.Shape
  T : Rings K shape
  [smooth : ∀i,Algebra.Smooth ℂ (T.R i)]
  F : T.Presentation
  u : T.H k
  L : ∀x,Cycle T k x ≃ₗ[ℂ] Cycle S k x
  along : ∀ {x y} (γ : Path x y),(∀t,(γ t) b≠0) → ∀a c,
    Related S γ k (L x a) (L y c) → Related T γ k a c
  pairs : ∀ x,(x b≠0) → ∀a,period T F x k u a=period S E x k w (L x a)
attribute [instance] Origin.smooth

def smooth [Nontrivial K] [∀i,Algebra.Smooth ℂ (S.R i)] : Origin S E w where
  b := 1
  ne := one_ne_zero
  shape := G
  T := S
  F := E
  u := w
  L _ := LinearEquiv.refl _ _
  along _ _ _ _ h := h
  pairs _ _ _ := rfl

end SharpPeriods.AlgebraicBundleOrigin
