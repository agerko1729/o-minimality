module

public import PeriodBoundaryChartModel.Theorem

@[expose] public section

/-!
# Simultaneous smooth frontier partitions for arbitrary affine family morphisms
-/

namespace SharpPeriods.BoundaryGeometricSystem

open Set Function Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Spreading admissible systems over any integral affine restriction
-/

section d82near

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin principal)
open BoundaryAffine (map)
open BoundaryChartModel (At Rational Model model qualifies)
open BoundaryCurveSystem (Realizes Agrees Qualifies steps)
open BoundaryRestriction (Link Field Stable Fiber pair chart Served)
open BoundaryDegrees (Trivial)
open RelativeBetti.Geometric (Piece Selectable Supports Partition)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open GeometricStrata (Site Generic)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
  [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  [IsAffineHom p.left][IsClosedImmersion i.left]

def Conclusion {B:Schemes.Space}[Smooth B.hom][CompactSpace B.left](f:B⟶S):Prop:=
  ∃v:Stable p i f,∀n,Realizes (chart p i n f v) ∧ (2≤n→Trivial (pair p i n f v))

variable {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A][IsDomain A]
    (g:affine A⟶S)(M:Model p i g)
open BoundaryPointSpread (openAt)
omit [IsDomain A] in
theorem apply {B:Schemes.Space}[Smooth B.hom][CompactSpace B.left][IsSeparated B.hom]
    (f:B⟶affine A)(u:Stable p i (f≫g))(h:BoundaryCurveSystem.Concludes M.R M.I f):
    Conclusion p i (f≫g):=by
  obtain ⟨v,r⟩:=h
  refine ⟨u,fun k=>⟨M.C.transfers f k u v (r k).1,fun a x=>?_⟩⟩
  have:=(r k).2 a x
  exact ((M.C.comparison f k u v).e x).surjective.subsingleton

def Shrinks:Prop:=∃r:A,r≠0 ∧ ∀s,r∣s→s≠0→
  ∃(_:Smooth (affine (Localization.Away s)).hom),Conclusion p i (principal s≫g)

theorem of_model (a:∀x:Pt A,Qualifies M.R M.I x):Shrinks p i g:=by
  have b:map A A=𝟙 _:=by
    change specMap _=𝟙 _
    rw [show BoundaryAffine.inc A A=AlgHom.id ℂ A from rfl,Schemes.spec_id]
  have c:=BoundaryPointSpread.points A M.R M.I A (fun x=>(a (along (map A A) x)).2)
  obtain ⟨q,hq,w⟩:=openAt A M.R M.I A c
  obtain ⟨r,hr,e⟩:=BoundaryPointSpread.choose (BoundaryOff.image g.left.continuous (RelativeBetti.Geometric.selectable p i))
  refine ⟨q*r,mul_ne_zero hq hr,fun s hs hn=>?_⟩
  obtain ⟨t,ht⟩:=w s ((dvd_mul_right ..).trans hs) hn
  rw [b,Category.comp_id] at ht
  have u:Supports p i (range (principal s≫g).left):=by
    rw [RelativeBetti.Geometric.range_comp_left]
    exact e s ((dvd_mul_left ..).trans hs)
  have l:Stable p i (principal s≫g):=RelativeBetti.Local.stable _ _ (u.restricted _ _ _ Subset.rfl)
  exact ⟨t,apply p i g M _ l (BoundaryCurveSystem.conclude _ _ _ (fun x=>(a _).1) ht)⟩

theorem shrinks (h:∀x:Pt A,At p i (along g x)):Shrinks p i g:=by
  obtain ⟨N⟩:=model p i g
  exact of_model p i g N (fun x=>qualifies p i g N x (h x))

omit [CompactSpace X.left][LocallyOfFiniteType S.hom] in
theorem wholly (x:Point S)(h:Rational (fiber p x) ∅):At p i x:=by
  obtain ⟨N⟩:=model p i x
  have a:along x (𝟙 _)=x:=Category.id_comp _
  exact a ▸ BoundaryChartModel.wholly p i x N (𝟙 _) (a.symm ▸ h)

end d82near

/-!
## Simultaneous smooth frontier partitions for arbitrary affine family morphisms
-/

section d82joint

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin principal)
open BoundaryAffine (map)
open BoundaryChartModel (At Rational Model model qualifies)
open BoundaryCurveSystem (Realizes Agrees Qualifies steps)
open BoundaryRestriction (Link Field Stable Fiber pair chart Served)
open BoundaryDegrees (Trivial)
open RelativeBetti.Geometric (Piece Selectable Supports Partition)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open GeometricStrata (Site Generic)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {B:Schemes.Space}
/-- Several pairs may live over different bases. A common parameter space
need only map to those bases, with no smoothness condition on these maps. -/
structure Family (B:Schemes.Space) where
  S:Schemes.Space
  X:Schemes.Space
  Y:Schemes.Space
  p:X⟶S
  i:Y⟶X
  g:B⟶S
  [base:LocallyOfFiniteType S.hom]
  [source:LocallyOfFiniteType X.hom]
  [compact:CompactSpace X.left]
  [affine:IsAffineHom p.left]
  [closed:IsClosedImmersion i.left]
attribute [instance] Family.base Family.source Family.compact Family.affine Family.closed

def Test (F:Family B):=∀x,At F.p F.i (along F.g x)
def All (F:Family B):=∀x,Rational (fiber F.p (along F.g x)) ∅
theorem All.test {F:Family B}(h:All F):Test F:=fun x=>wholly F.p F.i _ (h x)

theorem near (F:Family B)(T:Site B)(h:Test F):
    ∃r:T.R,r≠0 ∧ ∀s,r∣s→s≠0→∃(_:Smooth (affine (Localization.Away s)).hom),
      Conclusion F.p F.i ((principal s≫T.enter)≫F.g):=by
  obtain ⟨r,hr,t⟩:=shrinks F.p F.i (T.enter≫F.g) (by
    intro x;rw [Schemes.along_comp];exact h _)
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨a,b⟩:=t s hs ht
  exact ⟨a,by rw [Category.assoc];exact b⟩

variable {ι:Type}[Fintype ι](D:ι→Family B)
def Every (U:Piece B):=∀i,Conclusion (D i).p (D i).i (U.enter≫(D i).g)

theorem generic [Nonempty ι](h:∀i,Test (D i)):Generic (Every D) (fun _=>True):=by
  intro X _
  choose r hr hs using fun i=>near (D i) X (h i)
  let s:=∏i,r i
  have hn:s≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hr i
  have e (i):=hs i s (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) hn
  let Y:=X.shrink s hn
  have :Smooth Y.space.hom:=(e (Classical.arbitrary ι)).choose
  exact ⟨Y.piece,fun i=>(e i).choose_spec,X.shrink_open s hn⟩

variable [LocallyOfFiniteType B.hom][CompactSpace B.left]
  (W:TopologicalSpace.Closeds B.left){H:Set B.left→Prop}
theorem many (h:∀i,Test (D i))(e:Selectable H):
    ∃P:Partition B W,∀U∈P.pieces,Every D U ∧ H U.support:=by
  rcases isEmpty_or_nonempty ι with a|a
  · obtain ⟨P,hP⟩:=RelativeBetti.Geometric.partition W e
    exact ⟨P,fun t ht=>⟨fun i=>isEmptyElim i,hP t ht⟩⟩
  obtain ⟨P,hP⟩:=(generic D h).partition (e.mono fun _ _=>trivial) W e
  exact ⟨P,fun t ht=>⟨(hP t ht).1,(hP t ht).2.2⟩⟩

theorem absolute (h:∀i,All (D i))(e:Selectable H):
    ∃P:Partition B W,∀U∈P.pieces,Every D U ∧ H U.support:=
  many D W (fun i=>(h i).test) e

end d82joint

end
end SharpPeriods.BoundaryGeometricSystem
