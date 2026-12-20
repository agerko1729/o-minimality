module

public import PeriodDeligneCurveVariationRange

@[expose] public section

/-! # Variation of smooth families with arbitrary algebraic markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothCurveVariations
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

open DeligneCurveVariationRange (Outcome All)
open DeligneMultipleMarks (Reduced)
open DeligneCurveFamilies (model)
variable [Curves A] [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left] (p:Proper A)
    (V:Site (affine K)) (u:A.supports V.support)
def Ready (b:V.R) (_:b≠0) :=
  ∀ [Algebra.IsStandardSmooth ℂ (Away b)] [Smooth (affine (Away b)).hom]
    (h:A.supports (range (principal b≫V.enter).left)),Outcome A (principal b≫V.enter) h (Local A.p)
include p u in
theorem dense (q:Reduced A V) : ∃r:V.R,r≠0 ∧ ∀b,(d:b≠0) → r∣b → Ready A V b d := by
  rcases q with w|⟨⟨D⟩⟩
  · refine ⟨1,one_ne_zero,fun b d _ _ _ h => ?_⟩
    have f := DeligneCurveVariationRange.full A (principal b≫V.enter) h (DeligneMultipleMarks.full_more A V w b d)
    exact ⟨DeligneCurveVariationRange.has (f 1 0 2),fun _ => f 1 0 2,f 2 2 1⟩
  let B:=model A V.enter D
  have : Smooth B.p.left := SmoothOfRelativeDimension.smooth 1 _
  have : IsFinite (B.i≫B.p).left := D.finite
  have : Etale (B.i≫B.p).left := D.etale
  have : DeligneMarkedModel.Eligible B:=DeligneCurveFamilies.eligible A V.enter p D
  obtain ⟨r,hr,e⟩:=DeligneReducedSystems.dense B (DeligneCurveFamilies.fibers D) 2
  refine ⟨r,hr,fun b d t _ _ h => ?_⟩
  obtain ⟨_,_,a⟩:=e b d t
  have v : B.supports univ := by
    change Productive _ (range (along D.j)) _
    rw [D.real]
    exact u.restricted _ _ _ Subset.rfl
  have y : B.supports (range (principal b).left) := v.mono (preimage_mono (subset_univ _))
  let s:=a y
  have one:=s.first (by decide)
  have f:=DeligneCurveFamilies.transfer D (principal b) h y 1 p (d:=0) (l:=2)
  have g:=DeligneCurveFamilies.transfer D (principal b) h y 2 p (d:=2) (l:=1)
  exact ⟨f.1 ⟨s.variation 1 (by decide),one⟩,
    fun w => f.2 ⟨s.variation 1 (by decide),IsotrivialCurves.firstLocal B.p B.i (principal b) y (w.pull V.enter) one⟩,
    g.2 ⟨s.variation 2 le_rfl,s.other 2 le_rfl (by decide)⟩⟩

end SharpPeriods.DeligneSmoothCurveVariations


end

/-! ## Joint stratification in every cohomological degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothCurveVariations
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

open DeligneCurveVariationRange (Outcome All)
open DeligneMultipleMarks (Reduced)
open DeligneCurveFamilies (model)
variable {J:Type} [Finite J]
theorem many {Z:Type} [TopologicalSpace Z] {P:J→Set Z→Prop}
    (h:∀j,Selectable (P j)) : Selectable (fun V => ∀j,P j V) := by
  let := Fintype.ofFinite J
  have a (s:Finset J) : Selectable (fun V => ∀j∈s,P j V) := by
    induction s using Finset.induction with
    | empty => exact fun U e => ⟨univ,isOpen_univ,by rwa [univ_inter],fun _ _ => by simp⟩
    | insert j s _ t => simpa only [Finset.forall_mem_insert] using (h j).both t
  simpa only [Finset.mem_univ,true_implies] using a Finset.univ

variable (B:J→Family K) [∀j,Curves (B j)] [∀j,IsSeparated (B j).p.left]
def Piecewise (P:Piece (affine K)) :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom)
    (u:∀j,(B j).supports V.support),@Site.piece _ V hs=P ∧ ∀j,Outcome (B j) V.enter (u j) (Local (B j).p)
variable [∀j,SmoothOfRelativeDimension 1 (B j).p.left] (p:∀j,Proper (B j))
include p
theorem generic : Generic (Piecewise B) (fun V => ∀j,(B j).supports V) := by
  intro Q h
  obtain ⟨V,u,U,hU,eU⟩:=DeligneMultipleMarks.generic B p Q
  have t j : (B j).supports V.support:=(h j).mono (preimage_mono (by rw [eU];exact inter_subset_right))
  obtain ⟨r,hr,e⟩:=DeligneMultipleMarks.simultaneous (P:=fun j b d => Ready (B j) V b d)
    (fun j => dense (B j) (p j) V (t j) (u j))
  obtain ⟨a,ha,w⟩:=SpecializationStrata.generic_smooth V.R
  let b:=a*r
  have d:b≠0:=mul_ne_zero ha hr
  have m:Algebra.IsStandardSmooth ℂ (Away b):=SmoothProj.Pair.Good.product w r
  have s:Smooth (affine (Away b)).hom:=GeometricDirect.affine_smooth
  let P:=V.shrink b d
  have q j : (B j).supports P.support := (t j).mono (preimage_mono (V.shrink_inside b d))
  obtain ⟨W,hW,eW⟩:=V.shrink_open b d
  refine ⟨@Site.piece _ P s,⟨P,m,s,q,rfl,?_⟩,W∩U,hW.inter hU,
    eW.trans ((congrArg (W∩·) eU).trans (inter_assoc ..).symm)⟩
  exact fun j => e b d (dvd_mul_left ..) j (q j)

theorem simultaneous {E:Set (affine K).left→Prop} (h:Selectable E) :
    ∃D:Partition (affine K) univ,∀U∈D.pieces,Piecewise B U ∧ E U.support := by
  obtain ⟨D,r⟩:=(generic B p).partition (many (P:=fun j => (B j).supports) (fun j => selectable (B j).p (B j).i)) ⊤ h
  exact ⟨D,fun U e => ⟨(r U e).1,(r U e).2.2⟩⟩

end SharpPeriods.DeligneSmoothCurveVariations


end

/-! ## Smoothness and proper integral fibers suffice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSmoothCurveVariations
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

open DeligneCurveVariationRange (Outcome All)
open DeligneMultipleMarks (Reduced)
open DeligneCurveFamilies (model)
variable {J:Type} (B:J→Family K) [∀j,IsSeparated (B j).p.left]
def Conclusion (D:Partition (affine K) univ) [∀j,Curves (B j)] :=
  ∀P∈D.pieces,∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (hs:Smooth V.space.hom)
    (u:∀j,(B j).supports V.support),@Site.piece _ V hs=P ∧ ∀j,All (B j) V.enter (u j) (Local (B j).p)
def Stratified := ∃(_:∀j,Curves (B j)) (D:Partition (affine K) univ),Conclusion B D
variable [Finite J] [∀j,SmoothOfRelativeDimension 1 (B j).p.left]
theorem unconditional (p:∀j,Proper (B j)) : Stratified B := by
  have b j := DeligneCurveBase.smooth (B j) fun x => (p j x).2
  obtain ⟨D,r⟩:=(generic B p).all (many (P:=fun j => (B j).supports) (fun j => selectable (B j).p (B j).i))
  refine ⟨b,D,fun U e => ?_⟩
  obtain ⟨V,m,s,t,i,a⟩:=(r U e).1
  exact ⟨V,m,s,t,i,fun j => (a j).all⟩

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {J:Type}
  (B:J→Family K) [∀j,IsSeparated (B j).p.left] [Finite J] [∀j,SmoothOfRelativeDimension 1 (B j).p.left],
  (∀j,Proper (B j)) → Stratified B
theorem verified : Claims := @unconditional

end SharpPeriods.DeligneSmoothCurveVariations
