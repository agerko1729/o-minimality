module

public import PeriodPureDuo.Atlas

@[expose] public section

/-! # Purity and polarization on compact algebraic curves with a two-chart computation -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureDuo
open PureAtlas (names_w names_e names_j coordinates coordinates_eq fromPoint square absolute)
open Schemes

open PureSpan
variable {X Y : Space} {S:Type} [CommRing S] [Algebra ℂ S] {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]


open PureTwoRows
attribute [local instance] AlgebraicBundleRelative.scalar
variable {f:R→ₐ[ℂ] L} {g:S→ₐ[ℂ] L}

def Row (f:R→ₐ[ℂ] L) (g:S→ₐ[ℂ] L) (n a b:ℕ) :=
  ∃(U V:Type) (_:AddCommGroup U) (_:AddCommGroup V) (_:Module ℂ U) (_:Module ℂ V) (t:U→ₗ[ℂ]V),
    Nonempty (Coordinates f g n t) ∧ Dimensions t a b

theorem Coordinates.row {U V:Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    {t:U→ₗ[ℂ]V} {n a b} (E:Coordinates f g n t) (h:Dimensions t a b) : Row f g n a b :=
  ⟨U,V,inferInstance,inferInstance,inferInstance,inferInstance,t,⟨E⟩,h⟩

structure Data (f:R→ₐ[ℂ] L) (g:S→ₐ[ℂ] L) (a:ℕ) : Prop where
  forms : ∀ n,1<n → Subsingleton (DeRham.Omega ℂ R n) ∧ Subsingleton (DeRham.Omega ℂ S n) ∧
    Subsingleton (DeRham.Omega ℂ L n)
  functions : Row f g 0 1 a
  differentials : Row f g 1 a 1

theorem Data.table {a:ℕ} (H:Data f g a) {A:AlgebraicPairs.Covering 2 ℂ} [∀i,Algebra ℂ (A.ring i)]
    [PureSpan.Compatible A] (B:Charts A f g) : Table (PureSpan.S A) a := by
  obtain ⟨_,_,_,_,_,_,t,⟨E⟩,e⟩:=H.functions
  obtain ⟨_,_,_,_,_,_,u,⟨F⟩,d⟩:=H.differentials
  exact compute (B.curve H.forms) (E.model B) (F.model B) e d

theorem scheme (p:X⟶affine ℂ) (b:Y⟶X) [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [CompactSpace (Point X)] [IsEmpty Y.left]
    [SmoothOfRelativeDimension 1 X.hom] {a:ℕ} (A:Two X f g) (h:Data f g a) :
    PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b a := by
  have := locallyFinite p
  have := separated p
  let T := A.cover.regions b
  exact PureDiamond.polarized T p _ (h.table (A.charts p T))

structure Claims : Prop where
  smooth : ∀ {X : Space} {R S L : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    [CommRing L] [Algebra ℂ L] {f : R →ₐ[ℂ] L} {g : S →ₐ[ℂ] L} (_A : Two X f g) (n : ℕ)
    [SmoothOfRelativeDimension n (affine R).hom] [SmoothOfRelativeDimension n (affine S).hom],
    SmoothOfRelativeDimension n X.hom
  scheme : ∀ {X Y : Space} {R S L : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    [CommRing L] [Algebra ℂ L] {f : R →ₐ[ℂ] L} {g : S →ₐ[ℂ] L} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [CompactSpace X.left] [CompactSpace (Point X)] [IsEmpty Y.left] [SmoothOfRelativeDimension 1 X.hom]
    {a : ℕ} (_A : Two X f g), Data f g a → PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b a

theorem verified : Claims where
  smooth A n _ _ := A.smooth n
  scheme p b _ _ _ _ _ _ _ _ _ A H := scheme p b A H

end SharpPeriods.PureDuo
