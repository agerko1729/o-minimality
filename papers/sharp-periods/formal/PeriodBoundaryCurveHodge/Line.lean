module

public import PeriodBoundaryLogarithms.Theorem
public import PeriodBoundaryRationalCurves.Theorem
public import PeriodDeligneCurves

@[expose] public section

/-!
# Strict identification of all the Hodge and weight steps
-/

namespace SharpPeriods.BoundaryCurveHodge

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The punctured line in the scheme-theoretic theory of curves
-/

section d77poles

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap Point along)
open DeligneKummer (Poles Marks)
open DeligneLineBetti (distinct)
open DeligneNormalizedLine (homeomorph)
open PurePunctured (Compactification)
open DeligneMarked (Mark)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Curves Small)
open DeligneDimensionOne (Curve)
open DeligneGeometry (Mixed)
open BoundaryCanonical (Probe)
open DeligneLineHodge (W₀ F₁)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {n m:ℕ} (P:Poles ℂ n)
local notation "U" => affine (Poles.Ring P)

local instance domain:IsDomain P.Ring:=DeligneNormalizedLine.domain P
local instance integral:AlgebraicGeometry.IsIntegral (U).left:=(affine_isIntegral_iff (.of P.Ring)).mpr inferInstance

theorem small:Small U:=by
  let f:=Schemes.principal P.den
  have h:=f.left.isOpenEmbedding.isInducing.topologicalKrullDim_le
  refine h.trans ?_
  change topologicalKrullDim (PrimeSpectrum (Polynomial ℂ))≤1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,Polynomial.ringKrullDim_of_isNoetherianRing]
  have d:ringKrullDim ℂ=0:=ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance
  rw [d,zero_add]

theorem degree:Algebra.trdeg ℂ P.Ring=1:=by
  have :FaithfulSMul (Polynomial ℂ) P.Ring:=(faithfulSMul_iff_algebraMap_injective _ _).mpr P.injective
  have:=IsLocalization.isAlgebraic P.Ring (Submonoid.powers P.den)
  rw [←trdeg_add_eq ℂ (Polynomial ℂ),trdeg_eq_zero (R:=Polynomial ℂ),add_zero,Polynomial.trdeg_of_isDomain]

theorem curve:Curve U:=(DeligneDimensionOne.affineDegree _).trans (degree P)
theorem curves:Curves U:=DeligneCurveDimension.curves (small P)

theorem completed:Nonempty (Compactification U):=by
  have:=DeligneNormalizedLine.normal P
  obtain ⟨X,a,b,c,i,h,t⟩:=DeligneCurveCompletion.affine_curve P.Ring (degree P)
  refine ⟨⟨X,i,t.toFinset,?_⟩⟩
  ext y
  simp [PureMarks.W]

variable {P}(M:Marks P m)
abbrev marks:=MarkedLine.marks P.a M.b
abbrev locus:Mark U:=homeomorph P '' marks M
theorem finite:(locus M).Finite:=by
  apply Set.Finite.image
  rw [marks,←(distinct M).range]
  exact finite_range _
def iso:DeligneLineBetti.pair M≅pair (locus M):=
  DeligneExcision.iso (homeomorph P) (fun _=>(homeomorph P).injective.mem_set_image.symm)

end d77poles

/-!
## Regular units and endpoint classes in the compactification
-/

section d77trans

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap Point along)
open DeligneKummer (Poles Marks)
open DeligneLineBetti (distinct)
open DeligneNormalizedLine (homeomorph)
open PurePunctured (Compactification)
open DeligneMarked (Mark)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Curves Small)
open DeligneDimensionOne (Curve)
open DeligneGeometry (Mixed)
open BoundaryCanonical (Probe)
open DeligneLineHodge (W₀ F₁)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {n m:ℕ} (P:Poles ℂ n)
local notation "U" => affine (Poles.Ring P)
attribute [local instance] domain integral
variable {P}(M:Marks P m)(T:Compactification (affine P.Ring))
local notation "e" => iso M
local notation "W" => locus M
local notation "h" => distinct M
local notation "d" => pull 1 (Iso.inv e)
local notation "s" => DeligneLineHodge.mixed h
local notation "v" => Compactification.degreeOne T (finite M)

theorem compares (u:P.Ringˣ):d (DeligneLineHodge.period M u)=BoundaryLogarithms.period T (finite M) u:=by
  unfold DeligneLineHodge.period
  rw [PathHomology.restriction]
  apply PathHomology.equal
  intro p
  unfold PathCocycles.dlog
  apply congrArg PathCocycles.increment
  apply ContinuousMap.ext
  intro t
  change DeligneLineBetti.atPoint P ((homeomorph P).symm (p t)) (u:P.Ring)=(Schemes.affineHomeo _).symm (p t) (u:P.Ring)
  have g:=congrArg (Schemes.affineHomeo P.Ring).symm ((homeomorph P).apply_symm_apply (p t))
  change (Schemes.affineHomeo _).symm ((Schemes.affineHomeo P.Ring) _) = _ at g
  rw [Homeomorph.symm_apply_apply] at g
  exact DFunLike.congr_fun g _

theorem hodge:F₁ h≤((v).F 1).comap d:=by
  rw [DeligneLineHodge.units]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  change d (DeligneLineHodge.period M u)∈(v).F 1
  rw [compares M T]
  exact BoundaryLogarithms.hodge T _ u

theorem weight:W₀ h≤((v).W 0).comap d:=by
  rw [T.W]
  simp only [lt_self_iff_false,ite_false,ite_true]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  let f:=DelignePairWeights.forget (X:=PureCharts.SpaceOf (affine P.Ring)) W
  change pull 1 f (d (MarkedLine.eta h j))=0
  erw [←BettiModel.compound,MarkedLine.eta,PathHomology.restriction]
  refine PathHomology.exact_zero _ ℂ _ (MarkedLine.endpoint h j ∘ (homeomorph P).symm) (fun _=>rfl) ?_
  rintro _ ⟨x,_⟩
  exact x.prop.elim

end d77trans

/-!
## Strict identification of all the Hodge and weight steps
-/

section d77equal

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap Point along)
open DeligneKummer (Poles Marks)
open DeligneLineBetti (distinct)
open DeligneNormalizedLine (homeomorph)
open PurePunctured (Compactification)
open DeligneMarked (Mark)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Curves Small)
open DeligneDimensionOne (Curve)
open DeligneGeometry (Mixed)
open BoundaryCanonical (Probe)
open DeligneLineHodge (W₀ F₁)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {n m:ℕ} (P:Poles ℂ n)
local notation "U" => affine (Poles.Ring P)
attribute [local instance] domain integral
variable {P}(M:Marks P m)(T:Compactification (affine P.Ring))
local notation "e" => iso M
local notation "W" => locus M
local notation "h" => distinct M
local notation "d" => pull 1 (Iso.inv e)
local notation "s" => DeligneLineHodge.mixed h
local notation "v" => Compactification.degreeOne T (finite M)

theorem into:(s).Maps v d where
  rational _ p:=RationalHodge.integral _ (integral_pull 1 (e).inv p)
  weight j:=by
    change DeligneTate.weight (W₀ h) j≤_
    by_cases a:j<0
    · rw [DeligneTate.weight,ite_eq_left a];exact bot_le
    by_cases b:j≤1
    · rw [DeligneTate.weight,ite_eq_right a,ite_eq_left b]
      exact (weight M T).trans (Submodule.comap_mono ((v).up (by omega)))
    rw [T.W,ite_eq_right a,ite_eq_right (show j≠0 by omega),ite_eq_right (show j≠1 by omega),Submodule.comap_top]
    exact le_top
  hodge j:=by
    change DeligneTate.flag (F₁ h) j≤_
    by_cases a:j≤0
    · rw [T.H,PureOpen.one,ite_eq_left a,Submodule.comap_top];exact le_top
    by_cases b:j=1
    · subst j;exact hodge M T
    rw [DeligneTate.flag,ite_eq_right a,ite_eq_right b]
    exact bot_le

theorem back:(v).Maps s (pull 1 (e).hom) where
  rational _ p:=RationalHodge.integral _ (integral_pull 1 (e).hom p)
  weight j z p:=by
    obtain ⟨r,q,rfl⟩:=((into M T).identifies (backward 1 e).symm.surjective j).2.ge p
    change (backward 1 e) ((backward 1 e).symm r)∈(s).W j
    rwa [LinearEquiv.apply_symm_apply]
  hodge j z p:=by
    obtain ⟨r,q,rfl⟩:=((into M T).identifies (backward 1 e).symm.surjective j).1.ge p
    change (backward 1 e) ((backward 1 e).symm r)∈(s).F j
    rwa [LinearEquiv.apply_symm_apply]

abbrev actual:=DeligneCurves.mixed (curves P) (DeligneClosedSupports.finite (finite M)) 1
theorem agrees:actual M=v:=by
  let m':=DeligneClosedSupports.finite (finite M)
  have k:=DeligneCurves.integral (curves P) m' (curve P) 1
  have j:=(DeligneIntegralCurves.intrinsic (curve P) (show Compactification.Allowed W from .inl (finite M)) 1).smooth T
  refine (k.trans j).trans ?_
  rw [Compactification.relative,dite_eq_left (finite M)]
  rfl

theorem line:(actual M).Maps s (pull 1 (e).hom):=by
  obtain ⟨T⟩:=completed P
  rw [agrees M T]
  exact back M T

end d77equal

end
end SharpPeriods.BoundaryCurveHodge
