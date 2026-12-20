module

public import PeriodRelativeBettiRational.Compare

@[expose] public section

/-!
# Rational and complex relative derived images of arbitrary finite-type pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  basis : ∀ {X Y S : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] [IsClosedImmersion i.left] [LocallyOfFiniteType S.hom]
    (x : Image.space S) (U : Opens (Image.space S)), x ∈ U → ∃ V : Opens (Image.space S),
    x ∈ V ∧ V ≤ U ∧ ∀ k, Module.Finite ℤ (HZ (overPair p i V) k)
  resolution : ∀ {X Y S : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X)
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left],
    Nonempty (image p i ≅ (Q (Image.space S)).obj (positive (model p i)))
  comparison : ∀ {X Y S : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X)
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left] [LocallyOfFiniteType S.hom],
    QuasiIso (compare p i) ∧ Nonempty ((scalarExtension (Image.space S)).obj (image p i) ≅ Image.image p i) ∧
      ∀ k, Nonempty ((complexify _).obj (higher p i k) ≅ Image.cohomology p i k)
  evaluation : ∀ (P : TopPair.{0}) (k : ℕ) (x : cohom ℚ P k),
    Scalar.identify ℂ P k (coefHomology P k (u _ x)) = Scalar.includeQ P k x

theorem verified : Claims where
  basis p i _ _ _ _ := basis p i
  resolution p i _ _ _ := ⟨scheme p i⟩
  comparison p i _ _ _ _ := ⟨compare_quasi p i,⟨comparison p i⟩,fun k => ⟨compareHigher p i k⟩⟩
  evaluation := coef_eval

end SharpPeriods.RelativeBetti.Rational
