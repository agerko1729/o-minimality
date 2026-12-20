module

public import PeriodPureUnordered.Products

@[expose] public section

/-! # Pure and mixed cohomology of curves with unordered moving punctures -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnordered
open Schemes (Space Point along pull pr₁ pr₂ pullMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product)
open ProjectiveMotion (base target ambient graph Distinct)
open PureGraphCurves (Open)
open OrderedMarks (Splitting)
open PureGraphDescent (Absolute Models)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

variable (q:Z⟶S)
theorem counts (B:Splitting q n)(x:Point B.T):(OrderedMarks.Fiber q (along B.g x)).ncard=n:=by
  have s:OrderedMarks.Fiber q (along B.g x)=range (fun i=>along (B.m i) x):=by
    ext y
    constructor
    · exact fun h=>(B.full x y h).exists
    rintro ⟨j,rfl⟩
    change (x≫B.m j)≫q=x≫B.g
    rw [Category.assoc,B.first]
  rw [s,ncard_range_of_injective (OrderedMarks.Splitting.distinct q B x),Nat.card_fin]

theorem connected [Smooth S.hom][PreconnectedSpace S.left][IsFinite q.left][Etale q.left]:
    ∃ n:ℕ,∀x,(OrderedMarks.Fiber q x).ncard=n:=by
  cases isEmpty_or_nonempty (Point S)
  · exact ⟨0,fun x=>isEmptyElim x⟩
  let s:Point S:=Classical.choice inferInstance
  let B:=OrderedMarks.split q (OrderedMarks.Fiber q s).ncard
  obtain ⟨a,_⟩:=B.lifts s rfl
  have h:IsClopen (range B.g.left):=⟨B.g.left.isClosedMap.isClosed_range,B.g.left.isOpenMap.isOpen_range⟩
  have r:Function.Surjective B.g.left:=range_eq_univ.mp (h.eq_univ ⟨_,Schemes.origin a,rfl⟩)
  have:=IsotrivialCurves.smooth B.g
  refine ⟨(OrderedMarks.Fiber q s).ncard,fun x=>?_⟩
  obtain ⟨y,rfl⟩:=BoundaryDescent.onto B.g r x
  exact counts q B y

end SharpPeriods.PureUnordered
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureUnordered
open Schemes (Space Point along pull pr₁ pr₂ pullMap)
open GeometricPeriods (Pair)
open IntrinsicFibers (Product)
open ProjectiveMotion (base target ambient graph Distinct)
open PureGraphCurves (Open)
open OrderedMarks (Splitting)
open PureGraphDescent (Absolute Models)
open scoped Schemes
variable {S T L U V X Z:Space} {p:L⟶S}{n:ℕ}

open IsotrivialCurves (Fixed)
def Split (p:L⟶S):=∃ (T:Space)(g:T⟶S)(_ :IsProper g.left)(_ :Etale g.left),
  Function.Surjective g.left ∧Fixed (pr₂ p g)
def Constant (q:Z⟶S):=∃n:ℕ,∀x,(OrderedMarks.Fiber q x).ncard=n
theorem fixed (d:Fixed p):Split p:=by
  obtain ⟨X,a,b,c,⟨D⟩⟩:=d
  exact ⟨S,𝟙 S,inferInstance,inferInstance,fun x=>⟨x,rfl⟩,X,a,b,c,⟨D.pull _⟩⟩

variable [Smooth S.hom][CompactSpace S.left]
theorem result [LocallyOfFiniteType U.hom][CompactSpace U.left]
    (j:U⟶L)[IsOpenImmersion j.left](i:Z⟶L)[IsClosedImmersion i.left](l:Omits j i)
    [IsFinite (i≫p).left][Etale (i≫p).left](b:Split p)(c:Constant (i≫p)):Ready (j≫p):=by
  obtain ⟨T,g,_,_,a,d⟩:=b
  obtain ⟨n,t⟩:=c
  exact fun {_}=>isotrivial j i l g a d t

theorem actual [LocallyOfFiniteType L.hom][CompactSpace L.left](i:Z⟶L)[IsClosedImmersion i.left]
    [IsFinite (i≫p).left][Etale (i≫p).left](b:Split p)(c:Constant (i≫p)):Ready (inclusion i≫p):=
  fun {_}=>result _ i (removed i) b c

omit [CompactSpace S.left] in
theorem Ready.all [LocallyOfFiniteType U.hom][CompactSpace U.left]{u:U⟶S}(r:Ready u):
    ∃h:(RelativeBetti.family u (PureAtlas.mark U)).Trivializes,∀k,
    ∃D:Models (pair u _ h k),PureGraphCurves.Result (pair u _ h k) D.M:=by
  have e:IsEmpty (Point (PureAtlas.void U)):=⟨fun y=>isEmptyElim (Schemes.origin y)⟩
  obtain ⟨h,c⟩:=r (PureAtlas.mark U) e
  exact ⟨h,fun k=>⟨(c k).choose,(c k).all _⟩⟩

structure Claims :Prop where
  fixed:∀{S L:Space}{p:L⟶S},Fixed p→Split p
  connected:∀{Z S:Space}(q:Z⟶S)[Smooth S.hom][PreconnectedSpace S.left][IsFinite q.left][Etale q.left],Constant q
  complement:∀{S L Z:Space}[Smooth S.hom][CompactSpace S.left][LocallyOfFiniteType L.hom][CompactSpace L.left]
    (p:L⟶S)(i:Z⟶L)[IsClosedImmersion i.left][IsFinite (i≫p).left][Etale (i≫p).left],
    Split p→Constant (i≫p)→Ready (inclusion i≫p)
  any:∀{S L Z U:Space}[Smooth S.hom][CompactSpace S.left][LocallyOfFiniteType U.hom][CompactSpace U.left]
    (p:L⟶S)(i:Z⟶L)[IsClosedImmersion i.left][IsFinite (i≫p).left][Etale (i≫p).left]
    (j:U⟶L)[IsOpenImmersion j.left],Omits j i→Split p→Constant (i≫p)→Ready (j≫p)

theorem verified :Claims where
  fixed:=@fixed
  connected q _ _ _ _:=connected q
  complement _ i _ _ _ b c:=fun {_}=>actual i b c
  any _ i _ _ _ j _ l b c:=fun {_}=>result j i l b c

end SharpPeriods.PureUnordered
