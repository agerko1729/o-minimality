module

public import PeriodBoundaryTrace.Sum

@[expose] public section

/-!
# The pure data induced from a lift of a point
-/

namespace SharpPeriods.BoundaryTrace

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods Hodge.Decomposition

set_option autoImplicit false

noncomputable section

/-!
## Comparison of weight grades over each point of a fiber
-/

section d38comparison

open scoped Classical Schemes
open HodgeWeights (Flag)
open Schemes (along Point)
open MixedInverseImage (base pull)
open MixedFlags (System betti Accepted)
open BoundaryMaps (Agrees Matches)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)
  (W:Fin (l+1)→Flag P)(G:ℤ→Flag P)(S:System Q l k)

structure Matching:Prop where
  weights:∀i,Agrees C (W i) (S.W i)
  hodge:∀p,Agrees C (G p) (S.G p)
  rational:MixedInverseImage.Rational C

local notation "D" => betti W G S.a
local notation "U" => betti S.W S.G S.a

def identify {x:Point X}{y:Point Y}(e:along f x=y):MixedComparison.V P y ≃ₗ[ℂ] MixedComparison.V Q x:=
  e ▸ (base C x).symm
variable {C W G S}(h:Matching C W G S)
  {x:Point X}{y:Point Y}(e:along f x=y)(i:Fin l)

theorem identify_pull (a:∀u,MixedComparison.V P u):identify C e (a y)=pull C a x:=by
  cases e
  rfl

theorem agrees {T:Flag P}{K:Flag Q}(ht:Agrees C T K):
    RationalHodge.Agrees (identify C e) (T y) (K x):=by
  cases e
  intro v
  rw [ht x]
  change base C x ((base C x).symm v)∈T (along f x) ↔ _
  rw [LinearEquiv.apply_symm_apply]
  rfl

namespace Matching
include h
theorem weight (j:Fin (l+1)): RationalHodge.Agrees (identify C e) (W j y) (S.W j x):=agrees e (h.weights j)
theorem flags (j:ℕ):RationalHodge.Agrees (identify C e) ((D).H y i j) ((U).H x i j):=by
  let q:=identify C e
  let p:=S.a i+j
  have a:W i.castSucc y=(S.W i.castSucc x).comap q.toLinearMap:=SetLike.ext fun v=>(h.weight e _ v).symm
  have b:W i.succ y=(S.W i.succ x).comap q.toLinearMap:=SetLike.ext fun v=>(h.weight e _ v).symm
  have c:G p y=(S.G p x).comap q.toLinearMap:=SetLike.ext fun v=>(agrees e (h.hodge p) v).symm
  intro v
  change q v∈S.W i.castSucc x ⊔ S.W i.succ x ⊓ S.G p x ↔ v∈W i.castSucc y ⊔ W i.succ y ⊓ G p y
  have z (L M:Submodule ℂ (MixedComparison.V Q x)):
      (L ⊔ M).comap q.toLinearMap=L.comap q.toLinearMap ⊔ M.comap q.toLinearMap:=by
    apply Submodule.map_injective_of_injective (f:=q.toLinearMap) q.injective
    simp only [Submodule.map_sup,Submodule.map_comap_eq_of_surjective q.surjective]
  rw [a,b,c,←Submodule.comap_inf,←z]
  rfl

theorem fractions:RationalHodge.Agrees (identify C e)
    (RationalHodge.fractions (P.lattice.carrier y)) (RationalHodge.fractions (Q.lattice.carrier x)):=by
  cases e
  intro v
  change (base C x).symm v∈_ ↔ _
  rw [←h.rational x,LinearEquiv.apply_symm_apply]

def grade : (D).grade y i ≃ₗ[ℂ] (U).grade x i:=
  RationalHodge.map (identify C e) (h.weight e i.castSucc) (h.weight e i.succ)

theorem cls (v:MixedComparison.V P y):
    h.grade e i ((D).cls y i v)=(U).cls x i (identify C e v):=by
  unfold MixedComparison.Flags.cls
  have eqn:identify C e v∈(U).high x i ↔ v∈(D).high y i:=h.weight e i.succ v
  by_cases hv:v∈(D).high y i
  · rw [dite_eq_left hv,dite_eq_left (eqn.mpr hv)];rfl
  rw [dite_eq_right hv,dite_eq_right (mt eqn.mp hv),map_zero]

end Matching

end d38comparison

/-!
## The pure data induced from a lift of a point
-/

section d38source

open scoped Classical Schemes
open HodgeWeights (Flag)
open Schemes (along Point)
open MixedInverseImage (base pull)
open MixedFlags (System betti Accepted)
open BoundaryMaps (Agrees Matches)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  {l:ℕ}{k:ℕ→ℤ}(C:GeometricComparison.Compatible P Q f)
  (W:Fin (l+1)→Flag P)(G:ℤ→Flag P)(S:System Q l k)
abbrev elements (y:Point Y) (i:Fin l):=
  RationalHodge.graded (W i.castSucc y) (W i.succ y) (RationalHodge.fractions (P.lattice.carrier y))

variable {C W G S}(h:Matching C W G S)
  {x:Point X}{y:Point Y}(e:along f x=y)(i:Fin l)
local notation "D" => betti W G S.a
local notation "U" => betti S.W S.G S.a
namespace Matching

def source:HodgeStructure ((D).grade y i) (S.n i):=
  MixedInverseImage.Pure.transferred (h.grade e i) (S.graded.H x i)

theorem element (v:(D).grade y i):h.grade e i v∈elements S.W x i ↔ v∈elements W y i:=
  RationalHodge.maps _ (h.weight e _) (h.weight e _) (h.fractions e) v

theorem fixes (v:(D).grade y i)(hv:v∈elements W y i):(h.source e i).conjugate v=v:=
  (h.grade e i).injective ((MixedInverseImage.Pure.conjugate _ _ v).trans
    (S.rational.conjugation x i _ ((h.element e i v).mpr hv)))

theorem values (v:(D).grade y i)(hv:v∈elements W y i)(w:(D).grade y i)(hw:w∈elements W y i):
    ∃a:ℚ,(h.source e i).B v w=(a:ℂ):=
  S.rational.values x i _ ((h.element e i v).mpr hv) _ ((h.element e i w).mpr hw)

theorem source_tail (j:ℕ)(hj:j≤S.n i+1)(v:(D).high y i):
    v.val∈(D).H y i j ↔ ((D).low y i).mkQ v∈(h.source e i).pure.tail j:=by
  rw [source,MixedInverseImage.Pure.tail]
  exact (h.flags e i j v.val).symm.trans
    (S.graded.induced x i j hj (RationalHodge.restrict (identify C e) (h.weight e i.succ) v))

def value (a b:∀u,MixedComparison.V P u)(z:Point X):=
  (S.graded.H z i).B ((S.graded.H z i).conjugate ((U).cls z i (pull C a z))) ((U).cls z i (pull C b z))

theorem relates (a b:∀u,MixedComparison.V P u):
    (h.source e i).B ((h.source e i).conjugate ((D).cls y i (a y))) ((D).cls y i (b y))=
      value (S:=S) (C:=C) i a b x:=by
  rw [source,MixedInverseImage.Pure.form,MixedInverseImage.Pure.conjugate,h.cls,h.cls,identify_pull,identify_pull]
  rfl

end Matching

end d38source

end
end SharpPeriods.BoundaryTrace
