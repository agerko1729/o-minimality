module

public import PeriodTransverseBetti.Filtrations

@[expose] public section

/-!
# Mixed restriction and topological nearby cycles
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Transverse specialization of an arbitrary smooth flat bundle
-/

section n0ob

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology AlgebraicGeometry Schemes
open AlgebraicGeometry HodgeComparison HodgeSheaf
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
 [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
open TransverseSpecialization SpecializationRelative SpecializationPiece
attribute [local instance] HasDerivedCategory.standard
variable (V : Op X) (g : Op.ring V) (A : KM (F.affine V) g) (h : A.V 1 = ⊤)
  (x : zeroSet V g)
variable (t : SimpleZeros V g)
def SmoothObject :=
  SmoothDR F V g t ∧
    ∀ A : KM (F.affine V) g, A.V = (SpecializationSheaf.canonical F V g).V ∧ Algebraic F V g A ∧
      ∀(h : A.V 1 = ⊤) {l : ℕ} {depth : Fin l → ℕ} (B : HodgeBundles.Bifiltered F depth),
        FilteredJets F V g A h B ∧
          ∀ (d : Derivation ℂ (Op.ring V) (Op.ring V)) (c : Op.ring V),d g=1+c*g → Orders F V g A h B d

theorem smooth_object : SmoothObject F V g t :=
  ⟨smooth_dr F V g t,fun A => ⟨SpecializationRelative.unique A _,algebraic F V g A t,
    fun h _ _ B => ⟨filtered_jets F V g A h B t,fun d _ e => orders F V g A h B d e⟩⟩⟩

end n0ob

/-!
## Mixed restriction and topological nearby cycles
-/

section n0audit

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open AlgebraicGeometry GeometricPeriods
open TransverseSpecialization (Divisor)
open scoped AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
structure Claims : Prop where
  mixed : MixedInverseImage.Claims
  topological : ∀ (Y Z : TopCat.{0}) (g : Y → ℂ) (i : Z ⟶ Y) (A : Sh Y), SmoothAlong g i → Local i A →
    SmoothNearby g i A ∧ ∀ d : ℤ, Nonempty ((normalize g i).obj ((shifted Y d).obj A) ≅
      (shiftFunctor (derived Z) (d-1)).obj ((placed Z).obj ((back i).obj A)))
  pointwise : ∀ (X : Schemes.Space) [Smooth X.hom] (V : Op X) (g : Op.ring V),
    SimpleZeros V g ↔ Algebra.Smooth ℂ (target V g) ∧ Divisor (quotient V g) g
  bundle : ∀ (X : Schemes.Space) [Smooth X.hom] (M : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
    (V : Op X) (g : Op.ring V) (t : SimpleZeros V g), SmoothObject F V g t
  pair : ∀ (Y : Schemes.Space) [Smooth Y.hom] (V : Op Y) (S : Type) [CommRing S] [Algebra ℂ S]
    [Smooth (Schemes.affine S).hom] (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V) (T : Divisor p g)
    (P : Pair Y) (Q : Pair (Schemes.affine S)) (C : GeometricComparison.Compatible P Q (embedding V p)),
    (∀ (D : Image P) (E : Image Q), RegularSingular D.F → RegularSingular E.F → Complete V p g T C D E) ∧
    (∀ a b : ℤ, Complete V p g T C (GeometricGlobal.image P a) (GeometricGlobal.image Q b))
  canonical : ∀ (Y : Schemes.Space) [Smooth Y.hom] (V : Op Y) (S : Type) [CommRing S] [Algebra ℂ S]
    [Algebra.Smooth ℂ S] [Smooth (Schemes.affine S).hom] (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V)
    (T : Divisor p g) (P : Pair Y) (h : MixedInverseImage.Stable P (embedding V p)) (a b : ℤ),
    Canonical V p g T P h a b
  products : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom] (P : Pair Y) (i : X ⟶ Y),
    P.space.Trivializes → MixedInverseImage.Stable P i
  divisor : ∀ (Y : Schemes.Space) [Smooth Y.hom] (V : Op Y) (g : Op.ring V) (P : Pair Y)
    (t : SimpleZeros V g), P.space.Trivializes → OnDivisor V g P t

theorem verified : Claims where
  mixed := MixedInverseImage.verified
  topological _ _ g i A t h := ⟨smooth g i A t h, fun d => ⟨perverse g i A d t h⟩⟩
  pointwise _ _ V g := detected V g
  bundle _ _ _ _ _ := smooth_object
  pair _ _ V _ _ _ _ p g T _ _ C := ⟨complete V p g T C,global_image V p g T C⟩
  canonical _ _ V _ _ _ _ _ p g T P h := TransverseBetti.canonical V p g T P h
  products _ _ _ _ P i h := local_products P i h
  divisor _ _ V g P t := onDivisor V g P t

end n0audit

end
end SharpPeriods.TransverseBetti
