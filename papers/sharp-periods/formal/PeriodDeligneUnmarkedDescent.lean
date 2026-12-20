module

public import PeriodDeligneCurveFamilyDescent

@[expose] public section

/-! # An unmarked geometric presentation constructs all auxiliary markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnmarkedDescent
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
variable {ι:Type} (B:ι→Family K)

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)
abbrev entering {X:Space} {M:Mark X} (m:Algebraic M) := DeligneClosedSupports.inclusion m.choose
theorem realizes {X:Space} [LocallyOfFiniteType X.hom] {M:Mark X} (m:Algebraic M) : range (along (entering m))=M :=
  (DeligneClosedSupports.points _).trans m.choose_spec.symm
structure Cover where
  f : ∀i,(B i).X⟶A.X
  square : ∀i,f i≫A.p=(B i).p
  exception : Mark A.X
  closed : Algebraic exception
  finite : ∀x:Character K,((pre (inclusion A.p (specMap x)) exception) \ A.mark x).Finite
  outside : UniqueAway (joint f) (marks A ∪ exception)
variable {A B}
namespace Cover
variable (T:Cover A B)
abbrev all := marks A∪T.exception
abbrev total : Algebraic T.all := (DeligneClosedSupports.immersion A.i).union T.closed
abbrev j := entering T.total
abbrev source (i:ι) := replace (B i) (entering (T.total.pull (T.f i)))
abbrev target := replace A T.j
omit [Algebra.FiniteType ℂ K]
theorem whole : marks T.target=T.all:=realizes _
theorem domain (i:ι) : marks (T.source i)=pre (T.f i) (marks T.target) := by
  rw [whole];exact realizes _
def link (i:ι) : Map (T.source i) T.target :=
  ⟨T.f i,T.square i,fun _ y => (T.domain i).subset y⟩
theorem extra (x:Character K) : (T.target.mark x \ A.mark x).Finite := by
  refine (T.finite x).subset fun y hy => ⟨?_,hy.2⟩
  apply ((T.whole.subset ((fiber_mem A.p (specMap x) T.j y).mp hy.1))).resolve_left
  exact (fiber_mem A.p (specMap x) A.i y).not.mp hy.2
def presentation : Presentation A T.source where
  Z:=T.target.Y
  j:=T.j
  larger:=subset_union_left.trans T.whole.superset
  extra:=T.extra
  u:=T.link
  equal:=T.domain
  outside:= fun y h => T.outside y (fun r => h (T.whole.superset r))
end Cover

end SharpPeriods.DeligneUnmarkedDescent


end

/-! ## Unconditional variation given geometric maps over the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnmarkedDescent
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
variable {ι:Type} (B:ι→Family K)

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)
variable {A B} [Curves A] [IsSeparated A.p.left]
    [Finite ι] [∀i,IsSeparated (B i).p.left] [∀i,SmoothOfRelativeDimension 1 (B i).p.left]
variable (T:Cover A B) (p:∀i,Proper (B i))
include T p in
theorem stratified : Stratified A (∀i,Local (B i).p) := by
  have a i : IsSeparated (T.source i).p.left := inferInstanceAs (IsSeparated (B i).p.left)
  have b i : SmoothOfRelativeDimension 1 (T.source i).p.left := inferInstanceAs (SmoothOfRelativeDimension 1 (B i).p.left)
  exact DeligneCurveFamilyDescent.unconditional (B:=T.source) T.presentation p

theorem reduce {c d:Prop} (q:d→c) (t:Stratified A c) : Stratified A d := by
  obtain ⟨D,w⟩:=t
  refine ⟨D,fun U e => ?_⟩
  obtain ⟨V,m,s,h,r,a⟩:=w U e
  exact ⟨V,m,s,h,r,fun k => ⟨(a k).1,fun t => (a k).2 (t.imp_right q)⟩⟩

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {A:Family K}
    {ι:Type} {B:ι→Family K} [Curves A] [IsSeparated A.p.left]
    [Finite ι] [∀i,IsSeparated (B i).p.left] [∀i,SmoothOfRelativeDimension 1 (B i).p.left],
    Cover A B → (∀i,Proper (B i)) → Stratified A (∀i,Local (B i).p)
theorem verified : Claims:=@stratified

end SharpPeriods.DeligneUnmarkedDescent
