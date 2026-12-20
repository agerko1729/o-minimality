module

public import PeriodPureSubcover.Schemes

@[expose] public section

/-! # Filtered restriction along changes of affine covers -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureSubcover
open Schemes CoverIndependence

structure Claims : Prop where
  kernel : ∀ {l m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A : AlgebraicPairs.Covering l K}
    (f : Fin m → Fin l), PlainOrEmpty A → AffineDescent.LocalCover A f →
      Horizontal A (Leray.deleted f) ∧ Filtered A (Leray.deleted f)
  restriction : ∀ {l m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A : AlgebraicPairs.Covering l K}
    {B : AlgebraicPairs.Covering m K} (f : Fin m → Fin l) (b : Embeddings.Hom (Refinement.shift A f) B),
    Good f b → (Strict A ↔ Strict B) ∧ ∀ k, Bijective (Refinement.pull f k b) ∧
      ∀ j, (flag A k j).map (Refinement.pull f k b) = flag B k j
  covers : ∀ {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m} {b : Y ⟶ X}
    (T : Regions C b) (V : Regions D b) {K : Type} [CommRing K] [Algebra ℂ K]
    (p : X ⟶ affine K) (Z : Regions (both C D) b),
    (Strict (T.covering p) ↔ Strict (V.covering p)) ∧ ∀ k j x,
      compare T V p Z k x ∈ flag (V.covering p) k j ↔ x ∈ flag (T.covering p) k j

theorem verified : Claims where
  kernel f g h := ⟨deleted_rows f g h,filtered (deleted_rows f g h) (Leray.upper f)⟩
  restriction _ _ h := ⟨h.strict,fun k => ⟨h.bijective k,h.flag k⟩⟩
  covers T V _ _ _ p Z := ⟨strictness T V p Z,comparison T V p Z⟩

end SharpPeriods.PureSubcover
