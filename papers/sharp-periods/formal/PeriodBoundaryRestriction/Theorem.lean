module

public import PeriodBoundaryRestriction.Links

@[expose] public section

/-!
# Unrestricted descent with different integer-indexed presentations
-/

namespace SharpPeriods.BoundaryRestriction

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Descent from maps covering a dense open
-/

section d65des

open scoped Classical Schemes AlgebraicGeometry
open Schemes (Point along)
open MixedInverseImage (base Rational Integral)
open HodgeWeights (Flag)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Same Wt)
open BoundaryMaps (Matches Agrees Source)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
    {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System Q m b}
def Served (T:System P l a)(x:Y.left):=∃A:Source T,x∈range A.map.left ∧ Both A.S A.E

theorem serves [LocallyOfFiniteType i.left](t:Accepted T D)(u:Accepted U E)(r:Rational C)
    (h:SameFlags C T U)(q:Both U E):∀x∈range i.left,Served T x:=by
  obtain ⟨A,hA,ht⟩:=source C t u r h q
  exact fun x hx=>⟨A,hA ▸ hx,ht⟩

theorem dense (t:Accepted T D){V:Set Y.left}(hv:IsOpen V)(hd:Dense V)(s:∀x∈V,Served T x):Both T D:=by
  let A:Set (Source T):={c|Both c.S c.E}
  have e:∀x∈V,∃a∈A,x∈range a.map.left:=by
    intro x hx
    obtain ⟨c,h,k⟩:=s x hx
    exact ⟨c,k,h⟩
  exact (BoundaryMaps.criterion t A V hv hd e).2.2.mpr (fun _ ha=>ha)

variable (t:Accepted T D)(u:Accepted U E)(r:Rational C)(h:SameFlags C T U)
include t u r h
theorem dominant [LocallyOfFiniteType i.left](hv:Dense (interior (range i.left))):Both T D ↔ Both U E:=
  ⟨pulls C t u r h,fun g=>dense t isOpen_interior hv (fun x hx=>serves C t u r h g x (interior_subset hx))⟩

end d65des

/-!
## Admissibility from agreement of two fields of subspaces on the original fibers
-/

section d65field

open scoped Classical Schemes AlgebraicGeometry
open Schemes (Point along)
open MixedInverseImage (base Rational Integral)
open HodgeWeights (Flag)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Same Wt)
open BoundaryMaps (Matches Agrees Source)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
    {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System Q m b}
open Schemes (betti actual continuous_along)
open RelativeBetti (lattice)
open RelativeBetti.DiscMonodromy (points)
variable {L J S:Schemes.Space}[LocallyOfFiniteType S.hom](p:L⟶S)(j:J⟶L)(k:ℕ)

namespace Link
variable {p j k}{u:C(Point Y,Point S)}{v:C(Point X,Point S)}
  (A:Link p j k P u)(B:Link p j k Q v)(W F:ℤ→Field p j k)
def Records (T:System P l a)(x:Point Y):Prop:=
  ∀n,Wt T n x=A.copy (W n) x ∧ T.G n x=A.copy (F n) x

theorem agrees (h:v=u.comp (points i))(w:∀x:Point X,A.Records W F T (along i x))(z:∀x,B.Records W F U x):
    ∃C:GeometricComparison.Compatible P Q i,Integral C ∧ SameFlags C T U:=by
  obtain ⟨C,t,e⟩:=A.compatible B h
  refine ⟨C,t,fun n x=>?_,fun n x=>?_⟩
  · rw [(z x n).2,(w x n).2]
    exact e _ x
  rw [(z x n).1,(w x n).1]
  exact e _ x

theorem covers [LocallyOfFiniteType i.left](h:v=u.comp (points i))
    (w:∀x:Point X,A.Records W F T (along i x))(z:∀x,B.Records W F U x)
    (t:Accepted T D)(g:Accepted U E)(q:Both U E):∀x∈range i.left,Served T x:=by
  obtain ⟨C,r,e⟩:=A.agrees B W F h w z
  exact serves C t g r.rational e q
end Link

end d65field

/-!
## Unrestricted descent with different integer-indexed presentations
-/

section d65cert

open scoped Classical Schemes AlgebraicGeometry
open Schemes (Point along)
open MixedInverseImage (base Rational Integral)
open HodgeWeights (Flag)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Same Wt)
open BoundaryMaps (Matches Agrees Source)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
    {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System Q m b}
open Schemes (betti actual continuous_along)
open RelativeBetti (lattice)
open RelativeBetti.DiscMonodromy (points)
variable {L J S:Schemes.Space}[LocallyOfFiniteType S.hom](p:L⟶S)(j:J⟶L)(k:ℕ)

structure Claims:Prop where
  maps:∀{X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
    {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
    {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System Q m b},Accepted T D→Accepted U E→Rational C→SameFlags C T U→
      (Both T D→Both U E) ∧ ([LocallyOfFiniteType i.left]→Dense (interior (range i.left))→(Both T D ↔ Both U E))
  link:∀{X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}{i:X⟶Y}
    {L J S:Schemes.Space}[LocallyOfFiniteType S.hom]{p:L⟶S}{j:J⟶L}{k:ℕ}
    {u:C(Point Y,Point S)}{v:C(Point X,Point S)}(A:Link p j k P u)(B:Link p j k Q v),
    v=u.comp (points i)→∃C:GeometricComparison.Compatible P Q i,Integral C ∧ ∀Z,Agrees C (A.copy Z) (B.copy Z)
  dense:∀{Y:Schemes.Space}[Smooth Y.hom]{P:Pair Y}{d:ℤ}{D:PerversePeriods.Realization P d}
    {l:ℕ}{a:ℕ→ℤ}{T:System P l a},Accepted T D→∀{V:Set Y.left},IsOpen V→Dense V→(∀x∈V,Served T x)→Both T D

theorem verified:Claims:=⟨fun C _ _ _ _ _ _ _ _ _ _ t u r h=>
  ⟨pulls C t u r h,fun hv=>dominant C t u r h hv⟩,fun A B=>A.compatible B,@dense⟩

end d65cert

end
end SharpPeriods.BoundaryRestriction
