module

public import PeriodBoundaryVanish.Theorem
public import PeriodDeligneDegreeZero

@[expose] public section

/-!
# Simultaneous admissibility in all degrees on common smooth pieces
-/

namespace SharpPeriods.BoundaryDegrees

open Set Function Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The trivial and degree-zero systems
-/

section d68zero

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open DeligneDegreeZero (zero)
open BoundaryRestriction (Link chart)
open BoundaryAffine (map)
open RelativeBetti.DiscMonodromy (points)
variable {S:Schemes.Space}[Smooth S.hom](P:Pair S)

abbrev Trivial:=∀x,Subsingleton (MixedComparison.V P x)
abbrev ConstantZero:=DeligneSubquotient.Both (zero P) 0 1
def Admissible:=∃(l:ℕ)(k:ℕ→ℤ)(U:System P l k),∀d(D:PerversePeriods.Realization P d),
    Accepted U D ∧ Both U D

def form (h:Trivial P):FiniteHodge.Form P where
  B _:=0
  good x:=by
    have:=h x
    refine ⟨fun _ _=>rfl,fun a ha=>(ha (Subsingleton.elim ..)).elim,?_⟩
    exact fun _ _ _ _=>⟨0,Int.cast_zero⟩
  flat _ _ _:=rfl

theorem pure (h:Trivial P):ConstantZero P:=
  ⟨DeligneDegreeZero.variation P,DeligneSystems.one (DeligneDegreeZero.realized P (form P h))⟩
theorem exists_system (h:ConstantZero P):Admissible P:=by
  obtain ⟨T,_,ht⟩:=h.2
  exact ⟨1,_,T,ht⟩
theorem automatic {l:ℕ}{a:ℕ→ℤ}{U:System P l a}{d:ℤ}{D:PerversePeriods.Realization P d}
    (t:Accepted U D)(z:Trivial P):Both U D:=by
  refine BoundaryMixed.single U D t (fun x _=>.inl ?_)
  have:=z x
  exact Subsingleton.elim _ _

end d68zero

/-!
## All degrees of a stable pair with only degree one possibly mixed
-/

section d68all

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open DeligneDegreeZero (zero)
open BoundaryRestriction (Link chart)
open BoundaryAffine (map)
open RelativeBetti.DiscMonodromy (points)
variable {S:Schemes.Space}[Smooth S.hom](P:Pair S)
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R]
  [IsScalarTower ℂ A R][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable (R)(g:S⟶affine A)(I:Ideal R)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed

open BoundaryDeleting (Stable)
open BoundaryIntrinsic (Canonical Realized)
variable [CompactSpace S.left](a:Stable R g I)
abbrev pair (n:ℕ):=BoundaryRestriction.pair (map A R) (cut I) n g a

def Vanishing:=∀x:Point S,∀n,Subsingleton (Cohomology (Schemes.actual (map A R) (cut I) (along g x)) (n+2))
theorem trivial (h:Vanishing R g I)(n:ℕ):Trivial (pair R g I a (n+2)):=by
  intro x
  let K:=chart (map A R) (cut I) (n+2) g a
  have :Subsingleton (BoundaryRestriction.Fiber (map A R) (cut I) (n+2) ((points g) x)):=h x n
  exact (K.dual x).injective.subsingleton

def All:Prop:=∃(a:Stable R g I)(T:BoundaryDeleting.System R g I a),BoundaryDeleting.Admissible R g I a T ∧
  Canonical R g I a T ∧ ∀n,Admissible (pair R g I a n) ∧ (n≠1→ConstantZero (pair R g I a n)) ∧
    (2≤n→Trivial (pair R g I a n))

theorem assemble (h:Realized R g I)(v:Vanishing R g I):All R g I:=by
  obtain ⟨b,U,u,w⟩:=h
  refine ⟨b,U,u,w,?_⟩
  intro n
  match n with
  | 0=>
    have q:=DeligneDegreeZero.degree (pair R g I b 0) rfl
    exact ⟨exists_system _ q,fun _=>q,by omega⟩
  | 1=>exact ⟨⟨2,_,U,u⟩,by omega,by omega⟩
  | n+2=>
    have t:=trivial R g I b v n
    have q:=pure _ t
    exact ⟨exists_system _ q,fun _=>q,fun _=>t⟩

end d68all

/-!
## Simultaneous admissibility in all degrees on common smooth pieces
-/

section d68cert

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open DeligneDegreeZero (zero)
open BoundaryRestriction (Link chart)
open BoundaryAffine (map)
open RelativeBetti.DiscMonodromy (points)
variable {S:Schemes.Space}[Smooth S.hom](P:Pair S)
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R]
  [IsScalarTower ℂ A R][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable (R)(g:S⟶affine A)(I:Ideal R)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryOff (Family At)
open RelativeBetti.Geometric (Piece Partition Selectable)
variable {B:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family B)
def Every (U:Piece B):=∀i,All (D i).R (U.enter≫(D i).map) (D i).I

variable [LocallyOfFiniteType B.hom][CompactSpace B.left]
  (W:TopologicalSpace.Closeds B.left){H:Set B.left→Prop}
theorem many (h:∀i,(D i).Test)(e:Selectable H):
    ∃Q:Partition B W,∀U∈Q.pieces,Every D U ∧ H U.support:=by
  obtain ⟨Q,hQ⟩:=BoundaryIntrinsic.many D W h e
  refine ⟨Q,fun U u=>⟨fun i=>assemble _ _ _ ((hQ U u).1 i) (fun x n=>?_ ),(hQ U u).2⟩⟩
  apply BoundaryVanish.fiber
  rw [Schemes.along_comp]
  exact h i _

variable (A)(J:Finset (Ideal R))
theorem affine_pairs (h:∀I∈J,∀x,At A R I x):
    ∃Q:Partition (affine A) univ,∀U∈Q.pieces,∀I∈J,All R U.enter I:=by
  obtain ⟨Q,hQ⟩:=BoundaryIntrinsic.affine_pairs A R J h
  exact ⟨Q,fun U hu I hi=>assemble _ _ _ (hQ U hu I hi) (fun x n=>BoundaryVanish.fiber _ _ (h I hi _) n)⟩

structure Claims:Prop where
  joint:∀{S:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family S)[LocallyOfFiniteType S.hom][CompactSpace S.left]
    (W:TopologicalSpace.Closeds S.left){H:Set S.left→Prop},(∀i,(D i).Test) → Selectable H →
    ∃Q:Partition S W,∀U∈Q.pieces,Every D U ∧ H U.support
  affine: ∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R)),
    (∀I∈J,∀x,At A R I x) → ∃Q:Partition (Schemes.affine A) univ,∀U∈Q.pieces,∀I∈J,All R U.enter I

theorem verified:Claims:=⟨@many,@affine_pairs⟩

end d68cert

end
end SharpPeriods.BoundaryDegrees
