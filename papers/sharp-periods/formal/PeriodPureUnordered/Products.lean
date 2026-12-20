module

public import PeriodPureUnordered.Complement

@[expose] public section

/-! # Admissibility of open curves in isotrivial families -/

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

variable [Smooth S.hom][LocallyOfFiniteType U.hom][CompactSpace U.left]
  (u:U⟶S)(v:V⟶U)[IsClosedImmersion v.left]

abbrev pair (h:(RelativeBetti.family u v).Trivializes)(k:ℕ):Pair S:=⟨U,V,u,v,k,Or.inl h⟩

def Ready:=∀{V:Space}(v:V⟶U)[IsClosedImmersion v.left],IsEmpty (Point V)→
  ∃h:(RelativeBetti.family u v).Trivializes,∀k,Absolute (pair u v h k)

variable [Smooth T.hom] (g:T⟶S)[IsProper g.left][Etale g.left]
omit [Smooth S.hom][CompactSpace U.left][Smooth T.hom][Etale g.left] in
theorem finitePull:LocallyOfFiniteType (pull u g).hom:=by
  have:LocallyOfFiniteType (pr₁ u g).left:=inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst u.left g.left))
  rw [←(pr₁ u g).w];infer_instance
omit [Smooth S.hom][LocallyOfFiniteType U.hom][Smooth T.hom][Etale g.left] in
theorem compactPull:CompactSpace (pull u g).left:=by
  have:QuasiCompact (pr₁ u g).left:=inferInstanceAs (QuasiCompact (Limits.pullback.fst u.left g.left))
  exact QuasiCompact.compactSpace_of_compactSpace (pr₁ u g).left

attribute [local instance] finitePull compactPull

theorem descent (r:Function.Surjective g.left)(z:Ready (pr₂ u g)):Ready u:=by
  intro W t _ w
  have e:IsEmpty (Point (pull (t≫u) g)):=⟨fun y=>w.false (along (pr₁ _ _) y)⟩
  obtain ⟨l,a⟩:=z (pullMap u g t) e
  have f:=BoundaryDescent.onto g r
  have b:(RelativeBetti.family u t).Trivializes:=(BoundaryRational.Products.descend (Schemes.geometric u t g) f (BoundaryCover.local_homeo g) l)
  exact ⟨b,fun k=>PureGraphDescent.trace (pair u t b k) g (Or.inl l) r f (a k)⟩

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

variable [Smooth S.hom][CompactSpace S.left][LocallyOfFiniteType U.hom][CompactSpace U.left]
attribute [local instance] finitePull compactPull

theorem ordered [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    (u:U⟶S) {b:Fin n→(S⟶X)} (v:Distinct b)(D:Open b U)(e:D.p=u):Ready u:=by
  intro V t _ w
  have h:=PureGraphDescent.product v D u e t w
  exact ⟨h,fun k=>PureGraphDescent.ordered v (pair u t h k) D e w⟩

variable (j:U⟶L)[IsOpenImmersion j.left](i:Z⟶L)[IsClosedImmersion i.left](l:Omits j i)
variable [IsFinite (i≫p).left][Etale (i≫p).left]
open IsotrivialCurves (Fixed)
include l in
theorem unordered (d:Fixed p)(t:∀x,(OrderedMarks.Fiber (i≫p) x).ncard=n):Ready (j≫p):=by
  obtain ⟨X,_,_,_,⟨D⟩⟩:=d
  let B:=OrderedMarks.split (i≫p) n
  have:=IsotrivialCurves.smooth B.g
  have:=QuasiCompact.compactSpace_of_compactSpace B.g.left
  intro W
  exact descent (j≫p) B.g (OrderedMarks.single (i≫p) t)
    (ordered _ (IsotrivialCurves.distinct D i B) (order D j i l B) (proj D j i l B)) (V:=W)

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

theorem size (q:Z⟶S)(g:T⟶S)(x:Point T):
    (OrderedMarks.Fiber (pr₂ q g) x).ncard=(OrderedMarks.Fiber q (along g x)).ncard:=by
  let e:OrderedMarks.Fiber (pr₂ q g) x ≃OrderedMarks.Fiber q (along g x):=
    ((Schemes.geometric q (𝟙 Z) g).point x).toEquiv
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,Nat.card_congr e]

variable [Smooth S.hom][CompactSpace S.left][LocallyOfFiniteType U.hom][CompactSpace U.left]
attribute [local instance] finitePull compactPull
variable (j:U⟶L)[IsOpenImmersion j.left](i:Z⟶L)[IsClosedImmersion i.left](l:Omits j i)
variable [IsFinite (i≫p).left][Etale (i≫p).left]
open IsotrivialCurves (Fixed)

include l in
theorem isotrivial (g:T⟶S)[IsProper g.left][Etale g.left](v:Function.Surjective g.left)
    (d:Fixed (pr₂ p g))(t:∀x,(OrderedMarks.Fiber (i≫p) x).ncard=n):Ready (j≫p):=by
  have:=IsotrivialCurves.smooth g
  have:=QuasiCompact.compactSpace_of_compactSpace g.left
  have:=immersion p g j
  have:IsFinite (pullMap p g i≫pr₂ p g).left:=by
    rw [Schemes.pullMap_snd]
    exact inferInstanceAs (IsFinite (Limits.pullback.snd (i≫p).left g.left))
  have:Etale (pullMap p g i≫pr₂ p g).left:=by
    rw [Schemes.pullMap_snd]
    exact inferInstanceAs (Etale (Limits.pullback.snd (i≫p).left g.left))
  have r (x:Point T):(OrderedMarks.Fiber (pullMap p g i≫pr₂ p g) x).ncard=n:=by rw [Schemes.pullMap_snd,size,t]
  have a:Ready (pullMap p g j≫pr₂ p g):=unordered _ _ (l.pull p g) d r
  rw [Schemes.pullMap_snd] at a
  exact fun {_}=>descent (j≫p) g v a

end SharpPeriods.PureUnordered
