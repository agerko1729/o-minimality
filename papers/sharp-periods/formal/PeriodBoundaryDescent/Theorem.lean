module

public import PeriodBoundaryDescent.Flags

@[expose] public section

/-!
# Smooth descent of rational mixed period filtrations and disc tests
-/

namespace SharpPeriods.BoundaryDescent

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along)
open MixedInverseImage (base dr copied)
open HodgeWeights (Flag Realizes fibers)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  (C:GeometricComparison.Compatible P Q f){d s:ℤ}
  (D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
variable {H:Flag P}{J:Flag Q}(h:BoundaryMaps.Agrees C H J)


open BoundaryMaps (Matches Agrees)
open MixedFlags (System Conditions Accepted)
open BoundaryMixed (MeromorphicTest Both)
open BoundaryOverlap (Weights)
open HodgeFlags (Step)
variable [Smooth f.left](hs:Function.Surjective f.left)
  {l:ℕ}{k:ℕ→ℤ}(S:System Q l k)(hc:MixedInverseImage.Rational C)(hS:Accepted S E)

abbrev W:=fun i=>define C (onto f hs) (S.W i)
abbrev G:=fun p=>define C (onto f hs) (S.G p)
def Invariant:=(∀i,Constant C (S.W i)) ∧ ∀p,Constant C (S.G p)

structure Result : Prop where
  rational : ∀i,HodgeWeights.Rational (W C hs S i)
  descent : Conditions (W C hs S) (G C hs S) D
  weights : ∀i,Agrees C (W C hs S i) (S.W i)
  hodge : ∀p,Agrees C (G C hs S p) (S.G p)
  tests : ∀T:System P l k,Matches C T S →
    T.W=W C hs S ∧ T.G=G C hs S ∧ Accepted T D ∧
    (MeromorphicTest T D ↔ MeromorphicTest S E) ∧ (Weights T ↔ Weights S) ∧ (Both T D ↔ Both S E)

include hc hS in
theorem result (h:Invariant C S):Result C D E hs S:=by
  have w (i):Agrees C (W C hs S i) (S.W i):=matched C _ (h.1 i)
  have g (p):Agrees C (G C hs S p) (S.G p):=matched C _ (h.2 p)
  have r (i):HodgeWeights.Rational (S.W i):=fun x=>S.rational.rational x i
  have a:=conditions C D E f.left.isOpenMap (onto f hs) hc w g r hS
  refine ⟨fun i=>rational C (w i) (onto f hs) hc (r i),a,w,g,?_⟩
  intro T ht
  have ew:T.W=W C hs S:=funext fun i=>unique C (w i) (onto f hs) (ht.2 i)
  have eg:T.G=G C hs S:=funext fun p=>unique C (g p) (onto f hs) (ht.1 p)
  have hT:Accepted T D:=by rw [Accepted,ew,eg];exact a
  exact ⟨ew,eg,hT,BoundaryMaps.descends C hT hS ht (by rw [hs.range_eq,interior_univ];exact dense_univ)⟩

include hS hc in
theorem criterion : Result C D E hs S ↔ Invariant C S:=
  ⟨fun e=>⟨fun i=>constant C (e.weights i),fun i=>constant C (e.hodge i)⟩,result C D E hs S hc hS⟩

structure Claims : Prop where
  smooth : ∀{X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
    (C:GeometricComparison.Compatible P Q f){d s:ℤ}(D:PerversePeriods.Realization P d)
    (E:PerversePeriods.Realization Q s)[Smooth f.left](hs:Function.Surjective f.left)
    {l:ℕ}{k:ℕ→ℤ}(S:System Q l k),MixedInverseImage.Rational C → Accepted S E →
    (Result C D E hs S ↔ Invariant C S)
  ungraded : ∀{X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
    (C:GeometricComparison.Compatible P Q f){d s:ℤ}(D:PerversePeriods.Realization P d)
    (E:PerversePeriods.Realization Q s)[Smooth f.left],Function.Surjective f.left →
    ∀J:Flag Q,Step E.image J → (Constant C J ↔ ∃!H:Flag P,Agrees C H J ∧ Step D.image H)

theorem verified : Claims where
  smooth:=@criterion
  ungraded C _ _ D E _ hs J e:=by
    constructor
    · intro c
      obtain ⟨H,h,hu⟩:=(exists_iff C (onto _ hs) J).mpr c
      exact ⟨H,⟨h,step C D E h (Scheme.Hom.isOpenMap _) (onto _ hs) e⟩,fun K hk=>hu K hk.1⟩
    rintro ⟨H,⟨h,_⟩,_⟩
    exact constant C h

end
end SharpPeriods.BoundaryDescent
