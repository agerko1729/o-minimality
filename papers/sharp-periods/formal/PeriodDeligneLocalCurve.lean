module

public import PeriodDeligneNormalAlgebra
public import PeriodPureComplement
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

/-! # Coordinate rings on smooth integral curves are Dedekind -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLocalCurve
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
variable {X:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
theorem dimension (s:Algebra.trdeg ℂ A=1) : Ring.DimensionLEOne A := by
  obtain ⟨n,f,i,t⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let R := MvPolynomial (Fin n) ℂ
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.IsIntegral R A := ⟨t⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr i
  have b : n=1 := by
    rw [←trdeg_add_eq ℂ R,trdeg_eq_zero (R:=R),add_zero] at s
    simpa [R,MvPolynomial.trdeg_of_isDomain] using s
  have : Ring.DimensionLEOne R := by
    unfold R;rw [b]
    exact Ring.DimensionLEOne.of_ringEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv
  exact Ring.DimensionLEOne.of_isIntegral R A

theorem dedekind (h:SmoothOfRelativeDimension 1 (affine A).hom) : IsDedekindDomain A := by
  have : Ring.DimensionLEOne A := dimension (by rw [PureIntrinsic.degree,PureIntrinsic.smooth h];simp)
  have : Smooth (affine A).hom := PureIntrinsic.regular (affine A)
  have : Algebra.Smooth ℂ A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P:=@Smooth) (φ:=CommRingCat.ofHom (algebraMap ℂ A))).mp this)
  have := DeligneNormalAlgebra.smooth A
  have := Algebra.FiniteType.isNoetherianRing ℂ A
  have : IsDedekindRing A := {}
  infer_instance

theorem localRing (C:Chart X) [Nonempty (affine C.ring).left] : IsDedekindDomain C.ring := by
  have : AlgebraicGeometry.IsIntegral (affine C.ring).left := isIntegral_of_isOpenImmersion C.enter.left
  have : IsDomain C.ring := (affine_isIntegral_iff C.ring).mp this
  have : SmoothOfRelativeDimension 1 (affine C.ring).hom := by
    rw [←C.enter.w]
    exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (C.enter.left≫X.hom))
  have : Smooth X.hom := PureIntrinsic.regular X
  exact dedekind ‹_›
end SharpPeriods.DeligneLocalCurve


end

/-! ## All stalks are valuation rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLocalCurve
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
variable {X:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
theorem atPrime (B C:Type) [CommRing B] [IsDedekindDomain B] [CommRing C] [IsDomain C]
    [Algebra B C] (p:Ideal B) [p.IsPrime] [IsLocalization.AtPrime C p] : ValuationRing C := by
  by_cases h : p=⊥
  · subst p
    have : IsFractionRing B C := by
      change IsLocalization (nonZeroDivisors B) C
      rw [show nonZeroDivisors B=(⊥:Ideal B).primeCompl by ext; simp]
      infer_instance
    let _ : Field C := IsFractionRing.toField B
    infer_instance
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B h C
  infer_instance

theorem stalk (x:X.left) : ValuationRing (X.left.presheaf.stalk x) := by
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  let C := Chart.fromOpen U hU
  have : Nonempty (affine C.ring).left := by
    have : x∈C.support := by rw [show C.support=U from hU.range_fromSpec];exact hx
    exact ⟨this.choose⟩
  have : IsDedekindDomain Γ(X.left,U) := localRing C
  let y : U := ⟨x,hx⟩
  let _ := TopCat.Presheaf.algebra_section_stalk X.left.presheaf y
  have := hU.isLocalization_stalk y
  exact atPrime Γ(X.left,U) _ (hU.primeIdealOf y).asIdeal
end SharpPeriods.DeligneLocalCurve


end

/-! ## Local assertions for smooth integral complex curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLocalCurve
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
variable {X:Space} [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
structure Claims : Prop where
  dimension : ∀(A:Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A],
    Algebra.trdeg ℂ A=1 → Ring.DimensionLEOne A
  dedekind : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    (C:Chart X) [Nonempty (affine C.ring).left], IsDedekindDomain C.ring
  local_valuation : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    (x:X.left), ValuationRing (X.left.presheaf.stalk x)
theorem verified : Claims := ⟨fun _ _ _ _ _ => dimension,fun _ _ _ C _ => localRing C,fun _ _ _ => stalk⟩
end SharpPeriods.DeligneLocalCurve
