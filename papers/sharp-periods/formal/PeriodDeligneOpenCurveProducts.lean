module

public import PeriodDeligneCurveSources

@[expose] public section

/-! # Simultaneous curve variations over a dense affine stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenCurveProducts
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)

open DeligneCurveSources (Source All)
variable {J:Type} [Finite J] (C:J→Family K) (s:∀j,Source (C j))
variable [∀j,Curves (C j)] [∀j,IsSeparated (C j).p.left]
def Goal (P:Piece (affine K)) :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom)
    (u:∀j,(C j).supports V.support),@Site.piece _ V hs=P ∧ ∀j,All (C j) V.enter (u j)
abbrev families (j:J⊕J) : Family K:=Sum.elim C (fun i=>(s i).full) j
section
omit [Finite J] [∀j,Curves (C j)] [∀j,IsSeparated (C j).p.left]
instance sep (j:J⊕J) : IsSeparated (families C s j).p.left := by
  cases j with
  | inl j => exact (s j).separated
  | inr j => exact (s j).sep
instance smooth (j:J⊕J) : SmoothOfRelativeDimension 1 (families C s j).p.left:=by
  cases j with
  | inl j => exact (s j).regular
  | inr j => exact (s j).smooth
theorem integral (j:J⊕J) : Integral (families C s j) := by
  cases j with
  | inl j=>exact (s j).integral
  | inr j=>exact fun x=>((s j).proper x).2
def Okay (V:Set (affine K).left) := ∀j,(families C s j).supports V
end
omit [∀j,Curves (C j)] [∀j,IsSeparated (C j).p.left] in
theorem chooseAll : Selectable (Okay C s) :=
  DeligneSmoothCurveVariations.many (P:=fun j=>(families C s j).supports)
    (fun j=>selectable (families C s j).p (families C s j).i)
theorem generic : Generic (Goal C) (Okay C s) := by
  intro Q h
  obtain ⟨V,u,U,hU,eU⟩:=DeligneIntegralMarks.many (families C s) (integral C s) Q
  have t j : (families C s j).supports V.support:=(h j).mono (preimage_mono (by rw [eU];exact inter_subset_right))
  obtain ⟨r,hr,e⟩:=DeligneMultipleMarks.simultaneous
    (P:=fun j b d => DeligneSmoothCurveVariations.Ready (s j).full V b d)
    (fun j => DeligneSmoothCurveVariations.dense (s j).full (s j).proper V (t (.inr j)) (u (.inr j)))
  obtain ⟨a,ha,w⟩:=SpecializationStrata.generic_smooth V.R
  let b:=a*r
  have d:b≠0:=mul_ne_zero ha hr
  have m:Algebra.IsStandardSmooth ℂ (Away b):=SmoothProj.Pair.Good.product w r
  have v:Smooth (affine (Away b)).hom:=GeometricDirect.affine_smooth
  let P:=V.shrink b d
  have q j : (families C s j).supports P.support := (t j).mono (preimage_mono (V.shrink_inside b d))
  obtain ⟨W,hW,eW⟩:=V.shrink_open b d
  refine ⟨@Site.piece _ P v,⟨P,m,v,fun j=>q (.inl j),rfl,?_⟩,W∩U,hW.inter hU,
    eW.trans ((congrArg (W∩·) eU).trans (inter_assoc ..).symm)⟩
  intro j
  apply DeligneCurveSources.all (C j) (principal b≫V.enter)
  · exact reduced (C j) (s j).E (s j).chart V (t (.inl j)) (u (.inl j)) b d (q (.inl j))
  exact (s j).second (A:=C j) (principal b≫V.enter) (q (.inl j)) (q (.inr j))
    (e b d (dvd_mul_left ..) j (q (.inr j))).second

end SharpPeriods.DeligneOpenCurveProducts


end

/-! ## Each stratum carries all degrees and both boundary tests on the original family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenCurveProducts
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)

open DeligneCurveSources (Source All)
variable {J:Type} [Finite J] (C:J→Family K) (s:∀j,Source (C j))
def Stratified (H:Set (affine K).left→Prop) :=
  ∃ (_:∀j,Curves (C j)) (_:∀j,IsSeparated (C j).p.left) (D:Partition (affine K) univ),
    ∀U∈D.pieces,Goal C U ∧ H U.support
include s in
theorem simultaneous {H:Set (affine K).left→Prop} (u:Selectable H) : Stratified C H := by
  have a j:Curves (C j):=(s j).small
  have b j:IsSeparated (C j).p.left:=(s j).separated
  obtain ⟨D,h⟩:=(generic C s).partition (chooseAll C s) ⊤ u
  exact ⟨a,b,D,fun U e => ⟨(h U e).1,(h U e).2.2⟩⟩
def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {J:Type} [Finite J] (C:J→Family K) (_:∀j,Source (C j)) {H:Set (affine K).left→Prop},
    Selectable H → Stratified C H
theorem verified:Claims:=@simultaneous
end SharpPeriods.DeligneOpenCurveProducts
