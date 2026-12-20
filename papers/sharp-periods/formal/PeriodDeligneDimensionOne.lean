module

public import PeriodDeligneGenericNormalization

@[expose] public section

/-! # The complex structure of a scheme function field -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimensionOne
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneGenericNormalization (R field generic source)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left]
@[instance_reducible] def scalars : Algebra ℂ (field X.left) :=
  (Spec.preimage (source X.left≫X.hom)).hom.toAlgebra
def degree := letI:=scalars X;Algebra.trdeg ℂ (field X.left)
def Curve := degree X=1

theorem base {A B:CommRingCat} [Algebra ℂ A] [Algebra ℂ B] [Algebra A B]
    (h:Spec.map (CommRingCat.ofHom (algebraMap A B))≫(affine A).hom=(affine B).hom) :
    IsScalarTower ℂ A B := by
  refine .of_algebraMap_eq' ?_
  have e : CommRingCat.ofHom (algebraMap ℂ B)=
      CommRingCat.ofHom (algebraMap ℂ A)≫CommRingCat.ofHom (algebraMap A B) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    exact h.symm
  exact congrArg CommRingCat.Hom.hom e

variable (U:X.left.Opens) (h:IsAffineOpen U)
abbrev chart := Chart.fromOpen U h (X:=X)
variable [Nonempty U]
theorem tower :
    letI:=scalars X
    letI:Algebra ℂ (R X.left U):=(chart X U h).algebra
    IsScalarTower ℂ (R X.left U) (field X.left) := by
  let _ := scalars X
  let _ : Algebra ℂ (R X.left U) := (chart X U h).algebra
  apply base
  have u : Spec.map (X.left.germToFunctionField U)≫h.fromSpec=source X.left :=
    h.fromSpecStalk_eq_fromSpecStalk (generic X.left U)
  have e : (affine (R X.left U)).hom=h.fromSpec≫X.hom := (chart X U h).enter.w.symm
  have b : (affine (field X.left)).hom=source X.left≫X.hom := Spec.map_preimage _
  change Spec.map (X.left.germToFunctionField U)≫(affine (R X.left U)).hom=(affine (field X.left)).hom
  rw [e,b,←Category.assoc,u]

theorem localDegree : Algebra.trdeg ℂ (chart X U h).ring=degree X := by
  let _ := scalars X
  let _ : Algebra ℂ (R X.left U) := (chart X U h).algebra
  have := tower X U h
  have := functionField_isFractionRing_of_isAffineOpen X.left U h
  have : Algebra.IsAlgebraic (R X.left U) (field X.left) := IsLocalization.isAlgebraic _ (nonZeroDivisors (R X.left U))
  change Algebra.trdeg ℂ (R X.left U)=Algebra.trdeg ℂ (field X.left)
  conv_rhs => rw [←trdeg_add_eq ℂ (R X.left U),trdeg_eq_zero (R:=R X.left U),add_zero]
end SharpPeriods.DeligneDimensionOne


end

/-! ## Every nonempty affine chart has the same dimension -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDimensionOne
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
open DeligneGenericNormalization (R field generic source)
variable (X:Space) [AlgebraicGeometry.IsIntegral X.left]
theorem chartDegree (C:Chart X) [Nonempty (affine C.ring).left] : Algebra.trdeg ℂ C.ring=degree X := by
  let U := C.enter.left.opensRange
  have h : IsAffineOpen U := isAffineOpen_opensRange C.enter.left
  have : Nonempty U := ⟨⟨_,mem_range_self (Classical.arbitrary (↥(affine C.ring).left))⟩⟩
  let D := chart X U h
  have r : range C.enter.left=range D.enter.left := (Chart.support_open_eq U h).symm
  let e := IsOpenImmersion.isoOfRangeEq C.enter.left D.enter.left r
  let f : affine C.ring⟶affine D.ring := Over.homMk e.hom (by
    rw [←D.enter.w,←Category.assoc,IsOpenImmersion.isoOfRangeEq_hom_fac,C.enter.w])
  have a : IsIso (specMap (algebraMapOf f)).left := by rw [spec_recover];exact inferInstanceAs (IsIso e.hom)
  have b : Bijective (algebraMapOf f) := isIso_SpecMap_iff.mp a
  exact (AlgEquiv.ofBijective _ b).trdeg_eq.symm.trans (localDegree X U h)

theorem affineDegree (A:Type) [CommRing A] [IsDomain A] [Algebra ℂ A] :
    letI:= (show AlgebraicGeometry.IsIntegral (affine A).left from (affine_isIntegral_iff (.of A)).mpr inferInstance)
    degree (affine A)=Algebra.trdeg ℂ A := by
  have := (show AlgebraicGeometry.IsIntegral (affine A).left from (affine_isIntegral_iff (.of A)).mpr inferInstance)
  let C : Chart (affine A) := ⟨.of A,𝟙 _⟩
  have : Nonempty (affine C.ring).left := ⟨(⟨⊥,inferInstance⟩:PrimeSpectrum A)⟩
  exact (chartDegree _ C).symm

theorem smooth [SmoothOfRelativeDimension 1 X.hom] : Curve X := by
  obtain ⟨C,h⟩ := DeligneSmoothCompletion.contains (Classical.arbitrary (↥X.left))
  have : Nonempty (affine C.ring).left := ⟨h.choose⟩
  have := DeligneLocalCurve.localRing C
  have : Smooth X.hom := PureIntrinsic.regular X
  have u : SmoothOfRelativeDimension 1 (affine C.ring).hom := by
    rw [←C.enter.w]
    exact inferInstanceAs (SmoothOfRelativeDimension (0+1) (C.enter.left≫X.hom))
  rw [Curve,←chartDegree X C,PureIntrinsic.degree,PureIntrinsic.smooth u];simp

structure Claims : Prop where
  cover : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] (C:Chart X) [Nonempty (affine C.ring).left],
    Algebra.trdeg ℂ C.ring=degree X
  smooth : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom],Curve X
theorem verified : Claims := ⟨@chartDegree,@smooth⟩
end SharpPeriods.DeligneDimensionOne
