module

public import PeriodCoverIndependence.Canonical

@[expose] public section

/-! # Cover-independent cohomology and periods of scheme pairs -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SharpPeriods.Schemes SharpPeriods.Embeddings
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {b : Y ⟶ X}
    [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion b.left]
    {l m n : ℕ} {C : Cover X l} {D : Cover X m} {E : Cover X n}
    (T : Regions C b) (V : Regions D b) (W : Regions E b)
    {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    (p : X ⟶ affine K) (k : ℕ)

/-- Classes agree across arbitrary affine covers. The identifications
compose, extend restriction for every subordinate labeling, and
preserve the ordinary relative period pairing on each base domain. -/
theorem verified :
    compare T T p k = LinearEquiv.refl K _ ∧
    (compare T V p k).trans (compare V W p k) = compare T W p k ∧
    (∀ (f : Fin m → Fin l) (h : Refines f C D), h.act T V p k = (compare T V p k).toLinearMap) ∧
    (∀ (S : AffineRings.Affine K) (P : Frames (T.covering p)) (Q : Frames (V.covering p))
      (U : Set S.Ambient) (z : Homotopy.Cohomology (T.covering p) k),
      Homotopy.pairing (V.atlas p (layout _ S Q) U) (compare T V p k z) =
        Homotopy.pairing (T.atlas p (layout _ S P) U) z) :=
  ⟨compare_self T p k,compose T V W p k,fun _ h => h.canonical T V p k,
    fun S P Q U z => same T V p k S P Q U z⟩

end SharpPeriods.CoverIndependence
