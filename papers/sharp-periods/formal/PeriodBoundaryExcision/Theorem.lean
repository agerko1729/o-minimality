module

public import PeriodBoundaryExcision.Comparison

@[expose] public section

/-!
# Admissibility and graded polarization preserved under proper relative modifications
-/

namespace SharpPeriods.BoundaryExcision

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Proper modifications of families and their induced integral comparison
-/

section d58pro

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open RationalHodge (Agrees)
open MixedComparison (V)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
variable {S:Schemes.Space}[Smooth S.hom](P Q:Pair S)
open DeligneModification (mark map)
open BoundaryPinching (Arrow Graph Hom total)
open DeligneExcision (UniqueAway)
/-- An actual modification on complex points. It is enough to have
properness and one-point fibers outside the marked locus. -/
structure Change where
  f:C(Point Q.X,Point P.X)
  proper:IsProperMap f
  base:∀x,along P.p (f x)=along Q.p x
  relative:mark Q.i=f ⁻¹' mark P.i
  points:UniqueAway f (mark P.i)

def ident:Point P.X≃ₜGraph P.space.bundle where
  toFun x:=⟨(along P.p x,x),rfl⟩
  invFun z:=z.val.2
  left_inv _:=rfl
  right_inv z:=Subtype.ext (Prod.ext z.prop rfl)
  continuous_toFun:=((Schemes.continuous_along P.p).prodMk continuous_id).subtype_mk _
  continuous_invFun:=continuous_snd.comp continuous_subtype_val

namespace Change
variable {P Q}(b:Change P Q)
def fiber:Hom Q.space.bundle P.space.bundle:=fun _ z=>⟨b.f z.val,(b.base _).trans z.prop⟩
theorem continuous_total:IsProperMap (total b.fiber):=by
  have h:total b.fiber=ident P ∘ b.f ∘ (ident Q).symm:=by
    funext z
    apply (ident P).symm.injective
    rfl
  rw [h]
  exact (ident P).isProperMap.comp (b.proper.comp (ident Q).symm.isProperMap)

def arrow:Arrow Q.space P.space where
  f:=b.fiber
  continuous_total:=b.continuous_total.continuous
  maps _ _ h:=b.relative.le h

theorem removes:Removes b.arrow where
  closed x:=(BoundaryPinching.fiber_proper b.fiber b.continuous_total x).isClosedMap
  full x:=Set.ext fun z=>Set.ext_iff.mp b.relative z.val
  outside x y hy:=by
    obtain ⟨v,hv,h⟩:=b.points y.val hy
    have t:along Q.p v=x:=by rw [←b.base,hv];exact y.prop
    exact ⟨⟨v,t⟩,Subtype.ext hv,fun z hz=>Subtype.ext (h _ (congrArg Subtype.val hz))⟩

def ofScheme (s:Q.X⟶P.X)[UniversallyClosed s.left](hp:s≫P.p=Q.p)
    (h:mark Q.i=along s ⁻¹' mark P.i)(g:UniqueAway (map s) (mark P.i)):Change P Q where
  f:=map s
  proper:=RelativeBetti.BaseChange.Ultra.proper s
  base x:=by change along P.p (along s x)=_; rw [←hp,Schemes.along_comp];rfl
  relative:=h
  points:=g

variable [IsSeparated P.X.hom][IsSeparated Q.X.hom]
def comparison (hk:Q.degree=P.degree):Comparison P Q:=b.removes.compare hk
end Change

end d58pro

/-!
## Admissibility and graded polarization preserved under proper relative modifications
-/

section d58end

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open RationalHodge (Agrees)
open MixedComparison (V)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
variable {S:Schemes.Space}[Smooth S.hom](P Q:Pair S)
variable {P Q}[IsSeparated P.X.hom][IsSeparated Q.X.hom](b:Change P Q)
  (hk:Q.degree=P.degree){l:ℕ}{k:ℕ→ℤ}(T:System Q l k){s:ℤ}(E:PerversePeriods.Realization Q s)

def Result:Prop:=(∀n,Excises b.arrow n) ∧ ∃U:System P l k,
    (b.comparison hk).Transfers T U ∧ ∀d(D:PerversePeriods.Realization P d),
    Accepted U D ∧ (Both U D ↔ Both T E)

theorem result (h:Accepted T E):Result b hk T E:=
  ⟨b.removes.excises,(b.comparison hk).transfer T E h⟩

def Claims:Prop:=∀{S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}
    [IsSeparated P.X.hom][IsSeparated Q.X.hom](b:Change P Q)
    (hk:Q.degree=P.degree){l:ℕ}{k:ℕ→ℤ}(T:System Q l k){s:ℤ}(E:PerversePeriods.Realization Q s),
    Accepted T E → Result b hk T E

theorem verified:Claims:=@result

end d58end

end
end SharpPeriods.BoundaryExcision
