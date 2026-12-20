module

public import PeriodPureSerre.Dimension

@[expose] public section

/-! # Coherent duality and integral Hodge structures on smooth curves over the projective line -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureSerre
open PureCurve (P L incl reverse)
open PureBirkhoff (M D w e)
open LaurentPolynomial (T)
variable {J:Type} [Fintype J] [DecidableEq J]

variable {A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    [Algebra P A] [Algebra P B] [Algebra L C]
    (f:A→ₐ[ℂ]C) (g:B→ₐ[ℂ]C)

variable {f g} [IsScalarTower ℂ P A] [IsScalarTower ℂ P B] [IsScalarTower ℂ L C]
    [IsDomain A] [IsDomain B] [IsDomain C]
open PureTrace (forms)
open PureCurve (affine torus)
attribute [local instance] PureTrace.action PureTrace.tower PureTrace.scalar AlgebraicBundleRelative.scalar

open CategoryTheory AlgebraicGeometry Schemes

theorem table [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B] [Algebra.Smooth ℂ C] (r:Split f g J):
    PureDuo.Data f g (PureLaurent.right r.d):=
  PureLaurent.table (fun _ h=>⟨PureFiniteLine.higher r.a PureCurve.affine h,
    PureFiniteLine.higher r.b PureCurve.affine h,PureFiniteLine.higher r.c torus h⟩) r.functions r.differentials r.constants

variable {X Y:Space} (p:X⟶ Schemes.affine ℂ) (b:Y⟶X)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [CompactSpace X.left] [CompactSpace (Point X)] [IsEmpty Y.left]

omit [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)] in
include p in
theorem smooth : Smooth X.hom := by
  rw [←p.w]
  change Smooth (p.left ≫ Spec.map (𝟙 _))
  rw [Spec.map_id]
  change Smooth (p.left ≫ 𝟙 (Schemes.affine ℂ).left)
  rw [Category.comp_id]
  infer_instance

theorem curve (H:PureDuo.Two X f g) (r:Raw f g J):
    ∃n,PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b n:=by
  have:=smooth p
  have:=PureMonic.chart H.l
  have:=PureMonic.chart H.r
  have:=PureMonic.chart H.o
  obtain ⟨u,v⟩:=PureDifferent.coordinateP
  have:=dimension (rank r.a PureCurve.affine u v)
  have:=dimension (rank r.b PureCurve.affine u v)
  have:=H.smooth 1
  let t:=(split r).some
  exact ⟨_,PureDuo.scheme p b H (table t)⟩

structure Claims:Prop where
  duality : ∀ {A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    [Algebra P A] [Algebra P B] [Algebra L C] [IsScalarTower ℂ P A] [IsScalarTower ℂ P B] [IsScalarTower ℂ L C]
    [IsDomain A] [IsDomain B] [IsDomain C] [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B] [Algebra.Smooth ℂ C]
    (f:A→ₐ[ℂ]C) (g:B→ₐ[ℂ]C) {J:Type} [Fintype J] [DecidableEq J],Raw f g J →
      ∃ r:Split f g J,PureLaurent.left r.d=1 ∧ Nonempty (PureLaurent.Split r.d f g 0) ∧
        Nonempty (PureLaurent.Split (PureLaurent.dual r.d (Equiv.refl J)) f g 1) ∧ PureDuo.Data f g (PureLaurent.right r.d)
  geometric : ∀ {A B C:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    [Algebra P A] [Algebra P B] [Algebra L C] [IsScalarTower ℂ P A] [IsScalarTower ℂ P B] [IsScalarTower ℂ L C]
    [IsDomain A] [IsDomain B] [IsDomain C] (f:A→ₐ[ℂ]C) (g:B→ₐ[ℂ]C) {J:Type} [Fintype J] [DecidableEq J]
    {X Y:Space} (p:X⟶ Schemes.affine ℂ) (b:Y⟶X)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [CompactSpace X.left] [CompactSpace (Point X)] [IsEmpty Y.left],PureDuo.Two X f g → Raw f g J →
    ∃n,PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b n

theorem verified:Claims where
  duality _ _ _ _ _ k:=by
    let r:=(split k).some
    exact ⟨r,r.constants,⟨r.functions⟩,⟨r.differentials⟩,table r⟩
  geometric _ _ _ _ _ _ _ p b _ _ _ _ _ _ _ H r:=curve p b H r

end SharpPeriods.PureSerre
