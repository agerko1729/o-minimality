module

public import PeriodBoundaryTrace.Polarization

@[expose] public section

/-!
# A necessary and sufficient test for descent of a mixed period variation
-/

namespace SharpPeriods.BoundaryTrace

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods Hodge.Decomposition

set_option autoImplicit false

noncomputable section

/-!
## Integral structures and preservation of common denominators
-/

section d38integral

open scoped Classical Schemes
open HodgeWeights (Flag)
open Schemes (along Point)
open MixedInverseImage (base pull)
open MixedFlags (System betti Accepted)
open BoundaryMaps (Agrees Matches)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)
  (W:Fin (l+1)→Flag P)(G:ℤ→Flag P)(S:System Q l k)

abbrev data : MixedComparison.Data Q S.n:=⟨betti S.W S.G S.a,S.graded⟩
variable {C W G S}(h:Matching C W G S)
variable (hs:Surjective (along f))(hc:BoundaryCover.Covering (along f))(y:Point Y)(i:Fin l)
local notation "F" => BoundaryCover.Fiber (along f)
local notation "D" => betti W G S.a
local notation "U" => betti S.W S.G S.a
namespace Matching


variable (r:MixedInverseImage.Integral C)
include r in
theorem identifies {x:Point X} (e:along f x=y):
    RationalHodge.Agrees (identify C e) (P.lattice.carrier y) (Q.lattice.carrier x):=by
  cases e
  intro v
  change (base C x).symm v∈_ ↔ _
  rw [←r x,LinearEquiv.apply_symm_apply]

include r in
theorem scaled (a:ℕ)(ha:∀x,along f x=y → RationalHodge.Scaled (data S) x a):
    RationalHodge.Scaled (data (h.system hs hc)) y a:=by
  let _:=BoundaryCover.enumeration hc.finite y
  let _:=inhabited_fiber hs y
  intro j v hv w hw
  have eqn: (h.combined hs hc y j).B v w=∑x:F y,(h.family y j x).B v w:=
    form (h.family y j) (h.same hs y j) v w
  change a • (h.combined hs hc y j).B v w∈RationalHodge.ZC
  rw [eqn,Finset.smul_sum]
  refine RationalHodge.ZC.sum_mem fun x _=>?_
  have e:=RationalHodge.maps _ (h.weight x.prop j.castSucc) (h.weight x.prop j.succ) (identifies y r x.prop)
  exact ha x.val x.prop j _ ((e v).mpr hv) _ ((e w).mpr hw)

end Matching

end d38integral

/-!
## Descent over a proper surjective étale map
-/

section d38result

open scoped Classical Schemes
open HodgeWeights (Flag)
open Schemes (along Point)
open MixedInverseImage (base pull)
open MixedFlags (System betti Accepted)
open BoundaryMaps (Agrees Matches)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)
  (W:Fin (l+1)→Flag P)(G:ℤ→Flag P)(S:System Q l k)
open BoundaryMixed (Both MeromorphicTest)
open BoundaryOverlap (Weights)
open BoundaryDescent (Invariant)
variable {d s:ℤ}(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
  [AlgebraicGeometry.Etale f.left][IsProper f.left](hs:Function.Surjective f.left)
  (r:MixedInverseImage.Rational C)(c:Invariant C S)(h:Accepted S E)

omit [AlgebraicGeometry.Etale f.left] [IsProper f.left] in
include r c in
theorem matching:Matching C (BoundaryDescent.W C hs S) (BoundaryDescent.G C hs S) S:=
  ⟨fun i=>BoundaryDescent.matched C _ (c.1 i),fun p=>BoundaryDescent.matched C _ (c.2 p),r⟩

def mixed : System P l k:=
  (matching C S hs r c).system (BoundaryDescent.onto f hs) (BoundaryCover.properCover f)

structure Result (T:System P l k) : Prop where
  correspondence:Matches C T S
  accepted:Accepted T D
  degrees:T.a=S.a ∧ T.n=S.n
  unique:∀R,Matches C R S → R.W=T.W ∧ R.G=T.G
  hodge:MeromorphicTest T D ↔ MeromorphicTest S E
  weight:Weights T ↔ Weights S
  tests:Both T D ↔ Both S E
  denominator:MixedInverseImage.Integral C → ∀y a,
    (∀x,along f x=y → RationalHodge.Scaled (data S) x a) → RationalHodge.Scaled (data T) y a

include h in
theorem result : Result C S D E (mixed C S hs r c):=by
  let R:=BoundaryDescent.result C D E hs S r h c
  have hm:Matches C (mixed C S hs r c) S:=⟨R.hodge,R.weights⟩
  obtain ⟨_,_,hd,ht,hu,hv⟩:=R.tests _ hm
  refine ⟨hm,hd,⟨rfl,rfl⟩,fun T hm=>⟨(R.tests T hm).1,(R.tests T hm).2.1⟩,ht,hu,hv,?_⟩
  exact fun hi y a e=>(matching C S hs r c).scaled (BoundaryDescent.onto f hs) (BoundaryCover.properCover f) y hi a e

include h hs r in
theorem criterion : Invariant C S ↔ ∃T,Result C S D E T:=by
  constructor
  · exact fun hc=>⟨_,result C S D E hs r hc h⟩
  rintro ⟨T,g⟩
  exact ⟨fun i=>BoundaryDescent.constant C (g.correspondence.2 i),fun p=>BoundaryDescent.constant C (g.correspondence.1 p)⟩

end d38result

/-!
## A necessary and sufficient test for descent of a mixed period variation
-/

section d38summary

open scoped Classical Schemes
open HodgeWeights (Flag)
open Schemes (along Point)
open MixedInverseImage (base pull)
open MixedFlags (System betti Accepted)
open BoundaryMaps (Agrees Matches)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)
  (W:Fin (l+1)→Flag P)(G:ℤ→Flag P)(S:System Q l k)

structure Claims : Prop where
  etale : ∀ {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
    {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)(S:System Q l k)
    {d s:ℤ}(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
    [AlgebraicGeometry.Etale f.left][IsProper f.left],
    Function.Surjective f.left → MixedInverseImage.Rational C → Accepted S E →
    (BoundaryDescent.Invariant C S ↔ ∃T,Result C S D E T)
  explicit : ∀ {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
    {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)(S:System Q l k)
    {d s:ℤ}(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
    [AlgebraicGeometry.Etale f.left][IsProper f.left]
    (hs:Function.Surjective f.left)(r:MixedInverseImage.Rational C)(c:BoundaryDescent.Invariant C S),
    Accepted S E → Result C S D E (mixed C S hs r c)

theorem verified : Claims:=⟨@criterion,@result⟩

end d38summary

end
end SharpPeriods.BoundaryTrace
