module

public import PeriodRelativeBettiImage.Realization

@[expose] public section

/-!
# Closed statements on the derived Betti image and its realizations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  compare : ∀ (S X Y : Schemes.Space) [LocallyOfFiniteType S.hom]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left],
      Nonempty (image p f ≅ (DerivedImage.Q (space S)).obj (DerivedImage.positive (family p f).cochainSheaves))
  system : ∀ (S X Y : Schemes.Space) [LocallyOfFiniteType S.hom]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left] (k : ℕ),
      (family p f).Trivializes → Nonempty (cohomology p f k ≅ ((family p f).rule k).sheaf)
  realizes : ∀ (S X Y : Schemes.Space) [Smooth S.hom]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (f : Y ⟶ X) [IsClosedImmersion f.left]
    (k : ℕ) (h : (family p f).Trivializes) (M : S.left.Modules) [SheafOfModules.IsLocallyFree M]
    [SheafOfModules.IsFiniteType M] (D : AlgebraicBundle.Connection M) (d : ℤ)
    (e : AnalyticDR.Realizes D (cohomology p f k) d),
      (∀ (O : S.left.Opens) (a : Γ(M,O)) (x : Schemes.Point S) (z : Schemes.betti p f x k),
        (dual p f k h D e x z).eval a = (fromImage p f k h D e).sectionClass a x z) ∧
      (∀ (x y : Schemes.Point S) (γ : Path x y) (w : ∀ i, Schemes.betti p f (γ i) k),
        AlgebraicBundle.Along D γ (fun i => dual p f k h D e (γ i) (w i)) ↔
          ∀ i j, Variation.Paths.includeClass p f k γ i rfl (w i) =
            Variation.Paths.includeClass p f k γ j rfl (w j))

theorem verified : Claims where
  compare _ _ _ _ _ _ p f _ := ⟨scheme p f⟩
  system _ _ _ _ _ _ p f _ k h := ⟨localSystem p f k h⟩
  realizes _ _ _ _ _ _ p f _ k h _ _ _ D _ e :=
    ⟨fun _ a x z => evaluation p f k h D e a x z,fun _ _ γ w => transport p f k h D e γ w⟩

end SharpPeriods.RelativeBetti.Image
