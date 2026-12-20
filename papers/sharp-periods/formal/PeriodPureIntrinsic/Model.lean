module

public import PeriodPureIntrinsic.Degree

@[expose] public section

/-! # The homogeneous coordinate ring of a smooth embedded curve -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureIntrinsic
open Schemes PureEmbedded SmoothProj PureProj
attribute [local instance] MvPolynomial.gradedAlgebra PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth
variable {X Y U T:Space} {m n:ℕ} (f:X⟶PureProjective.scheme m) [IsClosedImmersion f.left]

set_option maxHeartbeats 600000 in
theorem chart (i:Fin m) [IsDomain (Ring f i)] [SmoothOfRelativeDimension n X.hom] :
    Algebra.trdeg ℂ (Ring f i)=n:=by
  have:=Algebra.FiniteType.of_surjective _ (onto f i)
  have h:=HasRingHomProperty.comp_of_isOpenImmersion (@SmoothOfRelativeDimension n) (inc f i) X.hom inferInstance
  have b:inc f i ≫ X.hom=(Schemes.affine (Ring f i)).hom:=by
    rw [←f.w]
    exact (part f i).base (PureProjective.scheme m).hom (PureProj.enter (PureProjective.grading m) (PureProjective.axes m) (PureProjective.standard m) (basic i)).w
  rw [b] at h
  rw [degree];exact smooth h

variable [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]

include f in
theorem model :∃j,IsDomain (PureCone.Ring (Q f j)) ∧ Algebra.FiniteType ℂ (PureCone.Ring (Q f j)) ∧
    PureProjection.Curve (G f j) ∧ Nonempty (Model (Q f j) ≅ X):=by
  obtain ⟨j,d,v,k⟩:=presentation f
  have a:=PureProjection.standard _ _ (PureCone.homogeneous (Q f j)) (PureCone.onto (Q f j))
  have e:Algebra.trdeg ℂ (PureCone.Ring (Q f j))=2:=by rw [k,chart (n:=1) f j];norm_num
  exact ⟨j,inferInstance,Algebra.FiniteType.of_surjective _ (PureCone.onto (Q f j)),⟨a,Or.inr e⟩,v⟩

end SharpPeriods.PureIntrinsic
