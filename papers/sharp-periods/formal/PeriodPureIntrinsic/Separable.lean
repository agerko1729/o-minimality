module

public import PeriodPureEmbedded

@[expose] public section

/-! # Differential rank under integral separable normalization -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureIntrinsic
open KaehlerDifferential Module
variable {R A:Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra ℂ R] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A]
    [FaithfulSMul R A] [Algebra.IsIntegral R A]

abbrev Ω (R:Type)[CommRing R][Algebra ℂ R]:=KaehlerDifferential ℂ R

theorem tensor (n:ℕ)(b:Basis (Fin n) R (Ω R)) : Module.rank A (Ω A)=n:=by
  let K:=FractionRing R
  let L:=FractionRing A
  have:=FaithfulSMul.trans R A L
  let _:=FractionRing.liftAlgebra R L
  have:IsScalarTower ℂ R L:=.of_algebraMap_eq fun x=>by
    rw [IsScalarTower.algebraMap_apply R A L,←IsScalarTower.algebraMap_apply ℂ R A,
      IsScalarTower.algebraMap_apply ℂ A L]
  have:IsScalarTower ℂ K L:=FractionRing.instIsScalarTower R L
  have:=isAlgebraic_of_isFractionRing R A K L
  have:CharZero K:=charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have:=Algebra.FormallyEtale.of_isSeparable K L
  have:=isLocalizedModule_map ℂ R K (nonZeroDivisors R)
  let c:=Basis.ofIsLocalizedModule K (nonZeroDivisors R) (map ℂ ℂ R K) b
  let d:Basis (Fin n) L (Ω L):=(c.baseChange L).map (tensorKaehlerEquivOfFormallyEtale ℂ K L)
  have:=isLocalizedModule_map ℂ A L (nonZeroDivisors A)
  have k:Module.rank L (Ω L)=Module.rank A (Ω A):=by
    rw [IsLocalization.rank_eq L (nonZeroDivisors A) le_rfl,IsLocalizedModule.rank_eq _ le_rfl (map ℂ ℂ A L)]
  have:=Finite.of_basis d
  rw [←k,←finrank_eq_rank,finrank_eq_card_basis d,Fintype.card_fin]

end SharpPeriods.PureIntrinsic
