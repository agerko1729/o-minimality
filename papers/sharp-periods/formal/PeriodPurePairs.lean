module

public import PeriodPurePairs.Comparison

@[expose] public section

/-! # The compact contribution to mixed cohomology of two disjoint moving sets on a curve -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PurePairs
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
open PureGraphCurves (Open motion missing)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
variable {X Y Z:Space} {n m:ℕ} (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))
variable {b} (D:Open b Y)(i:Z⟶Y)
variable [Smooth S.hom][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
open PureInclusions (Distinct Incidence marked boundary marks_graph)
variable (v:Distinct b c)(t:Incidence c D i)
variable [CompactSpace S.left][IsClosedImmersion i.left]

open PureGraphCurves (labels compactPair)
open ProjectiveMotion (base inclusion model)
attribute [local instance] PureIntrinsic.points CompactHodge.hausdorff

local notation "R" => rightLabel c v
local notation "P" => compactPair R
local notation "Q" => marked c D v 1
local notation "H" => model c R _ (ProjectiveMotion.union c)
local notation "C" => ProjectiveMotion.M (base S X) (inclusion c) H 1
local notation "A" => fibers c D v
local notation "N" => curves c D v
variable (s:Point S)

theorem image:((flat c D v).field s).range=((N).M s).W 1:=by
  have w:=PureExcised.image (A s) ((N).finite s) (maps c D v s) ((labels R).finite s)
  change (value c D v s).range=((N).M s).W 1 at w
  rw [←w]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩:=(carrier c v s).surjective y
    exact ⟨z,(computes c D v s z).symm⟩
  rintro ⟨z,rfl⟩
  exact ⟨_,computes c D v s z⟩

theorem compatible:DeligneDescentFlags.Maps (flat c D v) C (N).M:=by
  intro x
  let e:=carrier c v x
  let f:=value c D v x
  let a:=(labels R).finite x
  have t:(DeligneMarked.mixed a 1).Maps ((N).M x) f:=by
    rw [←PureCompactPair.agrees a (PurePunctured.proper X) 1]
    exact (A x).functorial ((N).finite x) (PurePunctured.proper X) a _ (maps c D v x) 1
  have h:=ProjectiveMotion.matches_iso (base S X) (inclusion c) H 1 x
  have r (j):=((DeligneTransport.reflects _ e.injective h) j)
  refine ⟨?_,?_,?_⟩
  · intro y l
    refine ⟨1,by decide,?_⟩
    rw [one_smul]
    exact RelativeBetti.integral_pull 1 ((includePair c D v).pair x) l
  · intro j y hy
    obtain ⟨z,rfl⟩:=e.surjective y
    change (flat c D v).field x (carrier c v x z)∈((N).M x).W j
    rw [computes]
    exact t.weight j ((r j).1.le hy)
  intro j y hy
  obtain ⟨z,rfl⟩:=e.surjective y
  change (flat c D v).field x (carrier c v x z)∈((N).M x).F j
  rw [computes]
  exact t.hodge j ((r j).2.le hy)


theorem small (l:n≤1):(A s).Z.card≤1:=by
  have q:(↑(A s).Z:Set (Point (A s).X))=missing b s:=PureGraphCurves.same (leftLabel c v) s
  apply Finset.card_le_one.mpr
  intro x a y h
  obtain ⟨i,_,t⟩:=q.le a
  obtain ⟨j,_,u⟩:=q.le h
  have g:i=j:=Fin.ext (by have:=i.isLt;have:=j.isLt;omega)
  subst j
  exact t.symm.trans u

theorem onto (l:n≤1):(flat c D v).Onto:=by
  intro x y
  obtain ⟨w,h⟩:=PureExcised.surjective (A x) ((N).finite x) (small c D v x l) ((labels R).finite x) (maps c D v x) 0 y
  exact ⟨_,(computes c D v x w).trans h⟩

theorem result (l:n≤1):DeligneSubquotient.Both (N).M 0 2:=by
  have q:DeligneDescentFlags.Quotient (flat c D v) C (N).M:=⟨onto c D v l,compatible c D v⟩
  obtain ⟨_,t⟩:=ProjectiveMotion.standard (base S X) (inclusion c) H c (fun _ _=>rfl)
  exact DeligneSubquotient.quotientBoth q le_rfl (t.variation 1)

theorem strict (p:ℤ):
    ((C s).F p).map ((flat c D v).field s)=((N).M s).F p ⊓ ((N).M s).W 1 ∧
    ((C s).W p).map ((flat c D v).field s)=((N).M s).W p ⊓ ((N).M s).W 1:=by
  rw [←image]
  exact (compatible c D v s).strict p

theorem transport {x y:Point S}(γ:Path x y):
    (((N).M x).W 1).map (RelativeBetti.Monodromy.forms Q γ).toLinearMap=((N).M y).W 1:=by
  rw [←image,←image]
  ext u
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨_,(flat c D v).move γ z⟩
  rintro ⟨w,rfl⟩
  obtain ⟨z,rfl⟩:=(RelativeBetti.Monodromy.forms P γ).surjective w
  exact ⟨_,⟨z,rfl⟩,((flat c D v).move γ z).symm⟩

def Conclusion:=DeligneDescentFlags.Maps (flat c D v) C (N).M ∧
    (∀s,((flat c D v).field s).range=((N).M s).W 1) ∧
    (∀s p,((C s).F p).map ((flat c D v).field s)=((N).M s).F p ⊓ ((N).M s).W 1) ∧
    (∀x y (γ:Path x y),(((N).M x).W 1).map (RelativeBetti.Monodromy.forms Q γ).toLinearMap=((N).M y).W 1) ∧
    (n≤1→DeligneSubquotient.Both (N).M 0 2)

def Claims:=∀{S X Y:Space}[Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
    [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]{n m:ℕ}
    (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))(D:Open b Y)(v:Distinct b c),Conclusion c D v

theorem verified:Claims:=fun _ c D v=>⟨compatible c D v,image c D v,
  fun s p=>(strict c D v s p).1,fun _ _ γ=>transport c D v γ,result c D v⟩
end SharpPeriods.PurePairs
