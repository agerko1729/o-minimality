module

public import PeriodDeligneNormalization.Basic

@[expose] public section

/-! # Integral comparison when the marking contains the nonnormal locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
open CategoryTheory Schemes RelativeBetti DeligneModification
open scoped Schemes AffineRings
variable (f : R →ₐ[ℂ] S) (I : Ideal R)

theorem cut_iff (x : Character R) : specMap x∈mark (cut I) ↔ x∈AffineRings.V I := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨v,rfl⟩ := (affineHomeo (R ⧸ I)).surjective z
    change specMap v ≫ specMap (Ideal.Quotient.mkₐ ℂ I)=specMap x at hz
    rw [← spec_comp] at hz
    rw [← spec_inj hz]; exact ((AffineRings.quotientHomeo I) v).prop
  intro hx
  obtain ⟨v,e⟩ := (AffineRings.quotientHomeo I).surjective ⟨x,hx⟩
  use specMap v
  exact (spec_comp _ _).symm.trans (congrArg specMap (congrArg Subtype.val e))

def Covers : Prop := AffineRings.V (conductor f) ⊆ AffineRings.V I

theorem covers (h : I≤(conductor f).radical) : Covers f I := by
  intro z hz r hr
  obtain ⟨n,hn⟩ := h hr
  change z r=0
  by_contra t
  have e : z (r^n)=0 := hz hn
  rw [map_pow] at e
  exact pow_ne_zero _ t e

theorem off (h : Injective f) (d : Covers f I) :
    DeligneExcision.UniqueAway (DeligneModification.map (specMap f)) (mark (cut I)) := by
  intro y hy
  obtain ⟨x,rfl⟩ := (affineHomeo R).surjective y
  have e : ∃r∈conductor f,x r≠0 := by
    by_contra! a
    exact hy ((cut_iff I x).mpr (d a))
  obtain ⟨r,hr,hn⟩ := e
  obtain ⟨u,hu,t⟩ := point f h x r hr hn
  refine ⟨specMap u,(spec_comp u f).symm.trans (congrArg specMap hu),fun v hv => ?_⟩
  obtain ⟨w,rfl⟩ := (affineHomeo S).surjective v
  exact congrArg specMap (t _ (spec_inj ((spec_comp w f).trans hv)))

end SharpPeriods.DeligneNormalization


end

/-! ## Integral and complex relative comparison for finite normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
open CategoryTheory Schemes RelativeBetti DeligneModification
open scoped Schemes AffineRings
variable (f : R →ₐ[ℂ] S) (I : Ideal R)

open AlgebraicGeometry

theorem affine_type (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] :
    LocallyOfFiniteType (affine R).hom :=
  (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType) (φ:=CommRingCat.ofHom (algebraMap ℂ R))).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

theorem cut_closed : IsClosedImmersion (cut I).left :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective

theorem fin (h : Normalizes f) : IsFinite (specMap f).left :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom f.toRingHom)).mpr h.finite

theorem integral_iso [Algebra.FiniteType ℂ S] (h : Normalizes f) (d : Covers f I) (k : ℕ) :
    IsIso ((integral k).map (toPair (specMap f) (cut I))) := by
  have _ := finiteType f h
  have _ := fin f h
  have _ := cut_closed I
  have _ := affine_type R
  have _ := affine_type S
  have _ := BaseChange.affine_t2 R
  have _ := BaseChange.affine_t2 S
  exact DeligneModification.integral_iso _ _ (off f I h.inj d) k

end SharpPeriods.DeligneNormalization


end

/-! ## The normalization and the relative comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
open CategoryTheory Schemes RelativeBetti DeligneModification
open scoped Schemes AffineRings
variable (f : R →ₐ[ℂ] S) (I : Ideal R)

structure Claims : Prop where
  normal : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S),Normalizes f → ∀ [IsDomain S] [IsIntegrallyClosed S],
    let _ := ((incl S).comp f.toRingHom).toAlgebra
    IsFractionRing R (K S) ∧ IsIntegralClosure S R (K S)
  lift : ∀ {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] (f : R →ₐ[ℂ] S),Normalizes f →
    ∀(g : R →ₐ[ℂ] T),Injective g → ∀ [IsDomain S] [IsDomain T] [IsIntegrallyClosed T],
      ∃!u:S →ₐ[ℂ] T,u.comp f=g
  scheme : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (I : Ideal R) [Algebra.FiniteType ℂ S], Normalizes f → Covers f I → ∀k,
      IsIso ((integral k).map (toPair (specMap f) (cut I)))

theorem verified : Claims := ⟨@closure,@lifting,@integral_iso⟩

end SharpPeriods.DeligneNormalization
