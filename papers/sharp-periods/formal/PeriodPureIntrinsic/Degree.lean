module

public import PeriodPureIntrinsic.Separable

@[expose] public section

/-! # Dimension, transcendence degree and Kähler differentials -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureIntrinsic
open KaehlerDifferential Module
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A]

theorem degree [Algebra.FiniteType ℂ A]:Algebra.trdeg ℂ A=Module.rank A (Ω A):=by
  obtain ⟨n,f,i,t⟩:=exists_integral_inj_algHom_of_fg ℂ A
  let R:=MvPolynomial (Fin n) ℂ
  let _:=f.toRingHom.toAlgebra
  have:IsScalarTower ℂ R A:=.of_algebraMap_eq fun x=>(f.commutes x).symm
  have:Algebra.IsIntegral R A:=⟨t⟩
  have:FaithfulSMul R A:=(faithfulSMul_iff_algebraMap_injective _ _).mpr i
  rw [tensor n (mvPolynomialBasis ℂ (Fin n)),←trdeg_add_eq ℂ R,trdeg_eq_zero (R:=R),add_zero]
  simp [R,MvPolynomial.trdeg_of_isDomain]

open AlgebraicGeometry Schemes

theorem smooth {n:ℕ}(h:SmoothOfRelativeDimension n (affine A).hom):Module.rank A (Ω A)=n:=by
  obtain ⟨s,hs,v⟩:=(HasRingHomProperty.Spec_iff (P:=@SmoothOfRelativeDimension n)
    (φ:=CommRingCat.ofHom (algebraMap ℂ A))).mp h
  have e:∃d∈s,d≠0:=by
    by_contra! k
    have k':Ideal.span s≤⊥:=Ideal.span_le.mpr k
    rw [hs] at k'
    exact top_ne_bot (le_antisymm k' bot_le)
  obtain ⟨d,t,u⟩:=e
  have b:=v d t
  change RingHom.IsStandardSmoothOfRelativeDimension _ ((algebraMap A (Away d)).comp (algebraMap ℂ A)) at b
  rw [←IsScalarTower.algebraMap_eq,RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at b
  have:=b.isStandardSmooth
  have p:=powers_le_nonZeroDivisors_of_noZeroDivisors u
  have:Nontrivial (Away d):=(IsLocalization.injective (Away d) p).nontrivial
  have:=KaehlerDifferential.isLocalizedModule_map ℂ A (Away d) (Submonoid.powers d)
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
    IsLocalization.rank_eq (Away d) _ p,IsLocalizedModule.rank_eq _ p (map ℂ ℂ A (Away d))] at b
  exact b

end SharpPeriods.PureIntrinsic
