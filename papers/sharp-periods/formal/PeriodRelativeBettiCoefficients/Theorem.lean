module

public import PeriodRelativeBettiCoefficients.Fiber
public import PeriodRelativeBettiCoefficients.Perverse
public import PeriodRelativeBettiCoefficients.Derived

@[expose] public section

/-!
# The original rational sheaf and integral lattice of a smooth realization
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open Set CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  derived : ∀ {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left] (k : ℕ),
    (DerivedImage.cohomology (Image.space S) k).mapIso (Rational.comparison p i) =
      (cohomologyIso (Image.space S) k).app (Rational.image p i) ≪≫ Rational.compareHigher p i k
  inclusion : ∀ {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left]
    (k : ℕ) (h : Local.Stable (family p i)),
    into p i k ≫ (Rational.forget _).map (Local.localSystem p i k h).hom =
      (LocalSystem.rational p i k h).hom ≫ Coefficients.inclusion (family p i) k
  perverse : ∀ {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left]
    (k : ℕ) (h : Local.Stable (family p i)) {m : ℕ} (hm : Perverse.BoundedBy p i m) (d : ℤ),
    Perverse.extension d p i h hm k ≪≫ Perverse.complex d p i h hm k =
      (Perverse.derivedExtension _).mapIso (Perverse.rational d p i h hm k) ≪≫
        (Perverse.placeExtension d _).app (LocalSystem.localSystem (family p i) k) ≪≫
        (Perverse.place ℂ _ d).mapIso (fields p i k h)
  sections : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S} (D : GeometricPeriods.Image P)
    {x : Schemes.Point S} {U : Opens (Schemes.Point S)} (hx : x ∈ U) (u : (higher P).presheaf.obj (op U)),
    toDR D x ((higher P).presheaf.germ U x hx u) =
      ((AnalyticDR.sheafIso D.F D.comparison).hom.hom.app (op U)
        ((into P.p P.i P.degree).hom.app (op U) u) : (HodgeSheaf.solutions D.F).sections U).val x
  rational : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S} (D : GeometricPeriods.Image P)
    (x : Schemes.Point S), Function.Injective (toDR D x) ∧
      Set.range (toDR D x) = MixedComparison.rational D x ∧ Function.Bijective (complexified D x)
  integral : ∀ {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S} (D : GeometricPeriods.Image P)
    (x : Schemes.Point S), Set.range (fromIntegers D x) = MixedComparison.integral D x ∧
      (fromIntegers D x).ker = torsion P x ∧
      ∀ u : integralClasses P x, toDR D x ((fiber P x).symm ((Scalar.identify ℚ _ _).symm
        (Scalar.fromIntegral (P.space.pair x) P.degree u))) = fromIntegers D x u

theorem verified : Claims where
  derived p i _ k := Coefficients.derived p i k
  inclusion p i _ k h := on_rational p i k h
  perverse p i _ k h _ hm d := shifted p i k h hm d
  sections D _ _ hx u := agrees hx u D
  rational D x := ⟨injective D x,rational_range D x,bijective D x⟩
  integral D x := ⟨integral_range D x,integral_kernel D x,integral_factor D x⟩

end SharpPeriods.RelativeBetti.Coefficients
