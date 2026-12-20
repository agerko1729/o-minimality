module

public import PeriodPurePointed
public import PeriodBoundaryFinite

@[expose] public section

/-! # Lifting the generic point to a finite étale multisection -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureLocalCurves
open Schemes (Space Point along pull pr₁ pr₂ pullMap affine specMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product condition)
open IsotrivialCurves (square)
open PureUnordered (Split Constant Ready Omits)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

open GeometricStrata RelativeBetti.Geometric
open DeligneMarkedModel (restrict)
open DeligneMultipleMarks (Reduced simultaneous)
open DeligneMarkDichotomy (Dichotomy Full)
open DeligneIntrinsicFamilies (Proper)
open DeligneFamilyMap (Family)
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneCurveBase (Curves structureOn)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
open DeligneArrows (replace enlarge)
open PureUnorderedStrata (M)
open Schemes (principal)

open scoped TensorProduct
variable {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R][IsDomain K](g:K→ₐ[ℂ]R)

theorem algebra (j:Injective g):∃(B:Type)(_:CommRing B)(_:Algebra ℂ B)(t:R→ₐ[ℂ]B)(a:K),
    BoundaryFinite.DenseCover (t.comp g) a:=by
  let _:=g.toRingHom.toAlgebra
  have:IsScalarTower ℂ K R:=IsScalarTower.of_algebraMap_eq (fun x=>(g.commutes x).symm)
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ K R
  let F:=FractionRing K
  let C:=F ⊗[K] R
  have:Nontrivial C:=(Algebra.TensorProduct.includeLeft_injective (A:=F) (S:=K) (show Injective (algebraMap K R) from j)).nontrivial
  obtain ⟨I,_⟩:=Ideal.exists_maximal C
  let E:=C ⧸ I
  let _:=Ideal.Quotient.field I
  have:Module.Finite F E:=finite_of_finite_type_of_isJacobsonRing F E
  let h:R→ₐ[K]E:=(Ideal.Quotient.mkₐ K I).comp Algebra.TensorProduct.includeRight
  let u:R→ₐ[ℂ]E:=h.restrictScalars ℂ
  have:Algebra.FiniteType ℂ u.range:=Algebra.FiniteType.of_surjective u.rangeRestrict u.rangeRestrict_surjective
  have e:=BoundaryFinite.verified.field (u.rangeRestrict.comp g) u.range.val.toRingHom Subtype.val_injective h.commutes
  exact ⟨u.range,inferInstance,inferInstance,u.rangeRestrict,e⟩

end SharpPeriods.PureLocalCurves
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureLocalCurves
open Schemes (Space Point along pull pr₁ pr₂ pullMap affine specMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product condition)
open IsotrivialCurves (square)
open PureUnordered (Split Constant Ready Omits)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

open GeometricStrata RelativeBetti.Geometric
open DeligneMarkedModel (restrict)
open DeligneMultipleMarks (Reduced simultaneous)
open DeligneMarkDichotomy (Dichotomy Full)
open DeligneIntrinsicFamilies (Proper)
open DeligneFamilyMap (Family)
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneCurveBase (Curves structureOn)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
open DeligneArrows (replace enlarge)
open PureUnorderedStrata (M)
open Schemes (principal)

variable [IsDomain K] {R:Type}[CommRing R][Algebra ℂ R] (f:K→ₐ[ℂ]R)
abbrev origin:PrimeSpectrum K:=⟨⊥,inferInstance⟩

omit [Algebra.FiniteType ℂ K] in
theorem dominates (h:origin (K:=K)∈range (specMap f).left):Injective f:=by
  obtain ⟨x,v⟩:=h
  change PrimeSpectrum R at x
  change PrimeSpectrum.comap f.toRingHom x=origin at v
  have t:Ideal.comap f.toRingHom x.asIdeal=⊥:=congrArg PrimeSpectrum.asIdeal v
  apply (injective_iff_map_eq_zero _).mpr
  intro z r
  have a:z∈Ideal.comap f.toRingHom x.asIdeal:=by change f z∈x.asIdeal; rw [r];exact x.asIdeal.zero_mem
  rwa [t,Ideal.mem_bot] at a

omit [Algebra.FiniteType ℂ K][IsDomain K] in
theorem square_map (s:K):
    specMap (BoundaryFinite.restrict f s)≫principal s=principal (f s)≫specMap f:=by
  change specMap _≫specMap _=specMap _≫specMap _
  rw [←Schemes.spec_comp,←Schemes.spec_comp]
  apply congrArg specMap
  apply AlgHom.ext
  intro x
  change Localization.awayMapₐ f s (algebraMap K (Localization.Away s) x)=
    algebraMap R (Localization.Away (f s)) (f x)
  simp [IsLocalization.Away.map]

end SharpPeriods.PureLocalCurves
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureLocalCurves
open Schemes (Space Point along pull pr₁ pr₂ pullMap affine specMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product condition)
open IsotrivialCurves (square)
open PureUnordered (Split Constant Ready Omits)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

open GeometricStrata RelativeBetti.Geometric
open DeligneMarkedModel (restrict)
open DeligneMultipleMarks (Reduced simultaneous)
open DeligneMarkDichotomy (Dichotomy Full)
open DeligneIntrinsicFamilies (Proper)
open DeligneFamilyMap (Family)
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneCurveBase (Curves structureOn)
open PureGraphDescent (Models Absolute)
open PureGraphCurves (Result)
open DeligneArrows (replace enlarge)
open PureUnorderedStrata (M)
open Schemes (principal)

variable [IsDomain K]
def Multisection (u:U⟶affine K)(r:K):=∃ (T:Space)(w:T⟶affine (Schemes.Away r))(_ :IsFinite w.left)
    (_:Etale w.left),Function.Surjective w.left ∧∃a:T⟶U,a≫u=w≫principal r

theorem multisection (u:U⟶affine K)[LocallyOfFiniteType u.left](h:origin (K:=K)∈range u.left):
    ∃r:K,r≠0 ∧∀b:K,r∣b→b≠0→Multisection u b:=by
  obtain ⟨y,v⟩:=h
  obtain ⟨C,x,e⟩:=DeligneSmoothCompletion.contains y
  have:LocallyOfFiniteType U.hom:=by rw [←u.w];infer_instance
  have:Algebra.FiniteType ℂ C.ring:=inferInstance
  let g:=Schemes.algebraMapOf (C.enter≫u)
  have w:specMap g=C.enter≫u:=Schemes.spec_recover _
  have s:origin (K:=K)∈range (specMap g).left:=by
    rw [w];exact ⟨x,(congrArg u.left e).trans v⟩
  obtain ⟨B,_,_,t,r,d,a⟩:=algebra g (dominates g s)
  refine ⟨r,d,fun b hb ht=>?_⟩
  have k:=(a b hb ht).1
  let f:=t.comp g
  refine ⟨_,specMap (BoundaryFinite.restrict f b),k.finite,k.etale,k.onto,principal (f b)≫specMap t≫C.enter,?_⟩
  rw [Category.assoc,Category.assoc,←w,←Schemes.spec_comp,square_map]

end SharpPeriods.PureLocalCurves
