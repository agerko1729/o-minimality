module

public import PeriodBoundaryPinching.Theorem
public import PeriodBoundaryTate.Theorem

@[expose] public section

/-!
# An algebraic normalization with fixed identifications and marked sections
-/

namespace SharpPeriods.BoundaryCurves

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The canonical degree-one geometric quotient of a moving normalization
-/

section d33model

open scoped Classical AlgebraicGeometry Schemes AffineRings
open DeligneKummer
open MarkedScheme (model read Pt)
open Schemes (affine Point)
variable {B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {X Y:Schemes.Space}(p:X⟶affine B)(i:Y⟶X)

abbrev Cover := BoundaryPinching.Labeled (model M) (family p i)
variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
  (q:Cover M p i)

def pair : GeometricPeriods.Pair (affine B) where
  X:=X
  Y:=Y
  p:=p
  i:=i
  degree:=1
  stable:=q.stable

section
variable {C D E:Type}[TopologicalSpace C][TopologicalSpace D][TopologicalSpace E]
  {A:Family C D}{L:Family C E}(s:BettiModel.Model A L)

def reverse : BoundaryPinching.Arrow L A where
  f x := (s.fiber x).symm
  continuous_total := ((continuous_fst.comp continuous_subtype_val).prodMk s.backward).subtype_mk _
  maps x z := (s.symm.boundary x z).mp

theorem reverse_eq (x:C) : (reverse s).pair x=(s.pair x).inv:=by
  simp only [BoundaryPinching.Arrow.pair,BettiModel.Model.pair,Iso.trans_inv,Iso.symm_inv]
  rfl
end

open BoundaryProjection
def map : Map (MarkedScheme.pair M) (pair M p i q) where
  cycle x := ((reverse (MarkedScheme.comparison M)).push 1 x).comp (q.cycle 1 x)
  along γ _ _ h:= (reverse (MarkedScheme.comparison M)).travels γ 1 (q.movement 1 γ h)

theorem value (x:Pt B)(v:(model M).V x) :
    (map M p i q).field x (read M x v)=q.field 1 x v := by
  change (q.field 1 x) (pull 1 ((reverse (MarkedScheme.comparison M)).pair x) (read M x v))=_
  rw [reverse_eq]
  exact congrArg _ ((read M x).symm_apply_apply v)

theorem quotient : BoundaryTate.Quotient M (map M p i q) where
  integral x v h:=by
    obtain ⟨u,rfl⟩:=(read M x).surjective v
    rw [value]
    exact q.maps 1 x ((MarkedScheme.integral M x u).mp h)
  onto x v:=by
    obtain ⟨u,hu⟩:=q.surjective x v
    exact ⟨read M x u,(value M p i q x u).trans hu⟩
  lower x v hv:=by
    obtain ⟨u,rfl⟩:=(read M x).surjective v
    change (map M p i q).field x (read M x u)=0 at hv
    rw [value] at hv
    exact ⟨u,q.kernel x hv,rfl⟩

abbrev system := (quotient M p i q).system
theorem admissible {d:ℤ}(D:PerversePeriods.Realization (pair M p i q) d) :
    MixedFlags.Accepted (system M p i q) D ∧ BoundaryMixed.Both (system M p i q) D :=
  (quotient M p i q).admissible D

end d33model

/-!
## An algebraic normalization with fixed identifications and marked sections
-/

section d33scheme

open scoped Classical AlgebraicGeometry Schemes AffineRings
open DeligneKummer
open MarkedScheme (model read Pt)
open Schemes (affine Point)
variable {B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {X Y:Schemes.Space}(p:X⟶affine B)(i:Y⟶X)

open Schemes (along)
open MarkedScheme (base lift coord homeo insert)
open BoundaryPinching (Graph)

def source : Graph (model M).bundle≃ₜPt P.Ring where
  toFun:=lift M
  invFun x:=⟨(base P x,coord P x),MarkedScheme.inside P x⟩
  left_inv _:=Subtype.ext (Prod.ext (MarkedScheme.base_lift _ _) (MarkedScheme.coord_lift _ _))
  right_inv _:=MarkedScheme.unique P (MarkedScheme.base_lift _ _) (MarkedScheme.coord_lift _ _)
  continuous_toFun:=MarkedScheme.lift_continuous M
  continuous_invFun:=((Schemes.continuous_along _).prodMk (MarkedScheme.continuous P.t)).subtype_mk _

def target : Point X≃ₜGraph (family p i).bundle where
  toFun x:=⟨(along p x,x),rfl⟩
  invFun z:=z.val.2
  left_inv _:=rfl
  right_inv z:=Subtype.ext (Prod.ext z.property rfl)
  continuous_toFun:=((Schemes.continuous_along p).prodMk continuous_id).subtype_mk _
  continuous_invFun:=continuous_snd.comp continuous_subtype_val

structure Presentation where
  f : affine P.Ring ⟶ X
  [closed : UniversallyClosed f.left]
  over_base : f≫p=MarkedScheme.projection P
  onto : Surjective (along f)
  collision : Fin (m+1)→Fin (m+1)→Prop
  marked : Fin (m+1)→Prop
  same : ∀u v,base P u=base P v → (along f u=along f v ↔ u=v ∨
    ∃i j,coord P u=(model M).b (base P u) i ∧ coord P v=(model M).b (base P u) j ∧ collision i j)
  picks : ∀u,along f u∈range (along i) ↔ ∃j,coord P u=(model M).b (base P u) j ∧ marked j

attribute [instance] Presentation.closed
namespace Presentation
variable {M p i}(R:Presentation M p i)
omit [Smooth (affine B).hom] in
theorem base_eq (x:Pt P.Ring) : along p (along R.f x)=base P x :=
  (congrFun (Schemes.along_comp R.f p).symm x).trans (congrArg (fun j=>along j x) R.over_base)

def fiber : BoundaryPinching.Hom (model M).bundle (family p i).bundle :=
  fun x z=>⟨along R.f (lift M (MarkedScheme.insert M x z)),
    (R.base_eq _).trans (MarkedScheme.base_lift M _)⟩
theorem proper : IsProperMap (BoundaryPinching.total R.fiber) := by
  let _:=MarkedScheme.finite (P:=P)
  have h:BoundaryPinching.total R.fiber=target p i ∘ along R.f ∘ source M := by
    funext z
    apply (target p i).symm.injective
    rfl
  rw [h]
  exact (target p i).isProperMap.comp ((BaseChange.Ultra.proper R.f).comp (source M).isProperMap)

def cover : Cover M p i where
  f:=R.fiber
  proper:=R.proper
  onto x y:=by
    obtain ⟨v,hv⟩:=R.onto y.val
    have hj:base P v=x:=by rw [←R.base_eq,hv];exact y.2
    let a:(MarkedScheme.actual M).bundle.space x:=⟨v,hj⟩
    refine ⟨homeo M x a,Subtype.ext ?_⟩
    change along R.f ((homeo M x).symm (homeo M x a)).val=_
    rw [Homeomorph.symm_apply_apply]
    exact hv
  collision _:=R.collision
  marked _:=R.marked
  constant _:=.of_forall fun _=>⟨rfl,rfl⟩
  same x z w:=by
    let u:=lift M (MarkedScheme.insert M x z)
    let v:=lift M (MarkedScheme.insert M x w)
    have h₁:base P u=x:=MarkedScheme.base_lift M _
    have h₂:base P v=x:=MarkedScheme.base_lift M _
    have c:coord P u=z.val:=MarkedScheme.coord_lift M _
    have e:coord P v=w.val:=MarkedScheme.coord_lift M _
    have he:u=v ↔ z=w:=⟨fun h=>Subtype.ext (c.symm.trans ((congrArg (coord P) h).trans e)),
      fun h=>congrArg (lift M ∘ MarkedScheme.insert M x) h⟩
    rw [Subtype.ext_iff]
    change along R.f u=along R.f v ↔ _
    rw [R.same u v (h₁.trans h₂.symm),he,h₁,c,e]
  picks x z:=by
    let u:=lift M (MarkedScheme.insert M x z)
    change along R.f u∈range (along i) ↔ _
    rw [R.picks,show base P u=x from MarkedScheme.base_lift M _,
      show coord P u=z.val from MarkedScheme.coord_lift M _]
end Presentation

end d33scheme

end
end SharpPeriods.BoundaryCurves
