module

public import PeriodDeligneOpenFamilies

@[expose] public section

/-! # Cohomological quotients of smooth curve presentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveSources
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

open DeligneCurveFamilyDescent (Piecewise Stratified)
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
structure Source (A:Family K) where
  B:Family K
  [sep:IsSeparated B.p.left]
  [smooth:SmoothOfRelativeDimension 1 B.p.left]
  good:Proper B
  u:Map A B
  onto:∀(x:Character K) (k:ℕ),Surjective (field (k+1) u.arrow x)
attribute [instance] Source.sep Source.smooth

namespace Source
variable (R:Source A)
instance : Curves R.B:=DeligneCurveBase.smooth R.B fun x => (R.good x).2
variable [Curves A] [IsSeparated A.p.left]
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:R.B.supports (range g.left))
theorem transfer {q:Prop} (r:Outcome R.B g v q) : Outcome A g h q := by
  have s n a d l := DeligneFamilyMap.quotient g h v (n+1) R.u.arrow
    (DeligneCurveBase.maps R.u _) (fun x => R.onto x n) (a:=a) (d:=d) (l:=l)
  exact ⟨s 0 false 0 2 r.first, fun t => s 0 true 0 2 (r.admissible t),s 1 true 2 1 r.second⟩
end Source

variable {C:ι→Family K} [Finite ι] [∀i,Curves (C i)] [∀i,IsSeparated (C i).p.left]
    (R:∀i,Source (C i))
def Goal (P:Piece (affine K)) :=
  ∃(V:Site (affine K)) (_:Algebra.IsStandardSmooth ℂ V.R) (s:Smooth V.space.hom)
    (u:∀j,(C j).supports V.support),@Site.piece _ V s=P ∧ ∀j,Outcome (C j) V.enter (u j) (Local (R j).B.p)
def Okay (V:Set (affine K).left):= (∀j,(R j).B.supports V) ∧ (∀j,(C j).supports V)
omit [∀i,Curves (C i)] [∀i,IsSeparated (C i).p.left] in
theorem chooseAll : Selectable (Okay R) :=
  (DeligneSmoothCurveVariations.many (P:=fun i => (R i).B.supports)
    (fun i => selectable (R i).B.p (R i).B.i)).both
  (DeligneSmoothCurveVariations.many (P:=fun i => (C i).supports) (fun i => selectable (C i).p (C i).i))
theorem generic : Generic (Goal R) (Okay R) := by
  intro Q v
  obtain ⟨_,⟨V,m,s,t,rfl,r⟩,U,hU,eU⟩:=
    DeligneSmoothCurveVariations.generic (fun i => (R i).B) (fun i => (R i).good) Q v.1
  have a i : (C i).supports V.support := (v.2 i).mono (preimage_mono (eU.subset.trans inter_subset_right))
  exact ⟨_,⟨V,m,s,a,rfl,fun j => (R j).transfer V.enter (a j) (t j) (r j)⟩,U,hU,eU⟩

end SharpPeriods.DeligneProjectiveSources


end

/-! ## Descent to any singular family with jointly separating sources -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProjectiveSources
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

open DeligneCurveFamilyDescent (Piecewise Stratified)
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
variable {C:ι→Family K} [Finite ι] [∀i,Curves (C i)] [∀i,IsSeparated (C i).p.left]
    [Curves A] [IsSeparated A.p.left] (T:Presentation A C) (R:∀i,Source (C i))
theorem descent (w:∀x,Ready (T.f x) (T.J.mark x)) : Stratified A (∀i,Local (R i).B.p) := by
  let := Fintype.ofFinite ι
  obtain ⟨D,z⟩:=(generic R).partition (chooseAll R) ⊤ ((selectable A.p A.i).both (selectable T.J.p T.J.i))
  refine ⟨D,fun P h => ?_⟩
  obtain ⟨⟨V,m,s,t,rfl,r⟩,_,v,u⟩:=z P h
  exact ⟨V,m,s,v,rfl,(DeligneCurveFamilyDescent.outcome T V.enter v u t w r).all⟩

theorem Source.stratified (S:Source A) : Stratified A (Local S.B.p) := by
  let R (_:Unit):=S
  obtain ⟨D,z⟩:=(generic (C:=fun _ : Unit => A) R).all (chooseAll R)
  refine ⟨D,fun P h => ?_⟩
  obtain ⟨V,m,s,t,e,r⟩:=(z P h).1
  exact ⟨V,m,s,t (),e,(r ()).all⟩

def Claims:=∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {A:Family K} {ι:Type} {C:ι→Family K} [Finite ι] [∀i,Curves (C i)] [∀i,IsSeparated (C i).p.left]
    [Curves A] [IsSeparated A.p.left] (T:Presentation A C) (R:∀i,Source (C i)),
    (∀x,Ready (T.f x) (T.J.mark x)) → Stratified A (∀i,Local (R i).B.p)
theorem verified : Claims:=@descent

end SharpPeriods.DeligneProjectiveSources
