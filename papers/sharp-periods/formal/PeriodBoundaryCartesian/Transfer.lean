module

public import PeriodBoundaryCurveSystem.Theorem

@[expose] public section

/-!
# Comparison of the two Deligne filtrations by strict pullback
-/

namespace SharpPeriods.BoundaryCartesian

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Cartesian covariance of the closed relative locus on the actual fibers
-/

section d80fib

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap inclusion fiber fiberMap)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open BoundaryCurveSystem (Bound structureAt steps Agrees Realizes)
open Schemes (fiberLift pr₁ pr₂ pullMap actual)
open BoundaryDeleting (through through_left through_right)
open BoundaryAffine (bijective)
variable {S X Y B E H:Schemes.Space}
  (p:X⟶S)(i:Y⟶X)(q:E⟶B)(j:H⟶E)(g:B⟶S)

/-- A Cartesian square of schemes with exactly the induced marking on
complex points. The schemes defining the markings need not be isomorphic. -/
structure Cartesian where
  f:E ⟶ X
  square:IsPullback f.left q.left p.left g.left
  full:range (along j)=along f ⁻¹' range (along i)

namespace Cartesian
variable {p i q j g} (C:Cartesian p i q j g) (x:Point B)(y:Point S)(e:along g x=y)
local notation "u" => inclusion q x
local notation "v" => inclusion p y

include e in
theorem outer:IsPullback (u≫C.f).left (fiber q x).hom p.left y.left:=by
  subst y
  exact (IsPullback.of_hasPullback q.left x.left).paste_horiz C.square

def lift:fiber q x⟶fiber p y:=fiberLift p y (u≫C.f) (C.outer x y e).w
local notation "w" => lift C x y e
instance invertible:IsIso (w).left:=by
  let h:=C.outer x y e
  have a:(w).left=h.isoPullback.hom:=by
    apply Limits.pullback.hom_ext
    · exact (Limits.pullback.lift_fst ..).trans h.isoPullback_hom_fst.symm
    exact (Limits.pullback.lift_snd ..).trans h.isoPullback_hom_snd.symm
  rw [a]
  infer_instance
theorem comp:w≫v=u≫C.f:=Schemes.fiberLift_fac ..
theorem point (z:Point (fiber q x)):along v (along w z)=along C.f (along u z):=by
  have d:=congrArg (fun f=>along f z) (C.comp x y e)
  rwa [Schemes.along_comp,Schemes.along_comp,comp_apply,comp_apply] at d

variable [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom]
theorem marked (z:Point (fiber q x)):
    z∈range (along (fiberMap q x j)) ↔ along w z∈range (along (fiberMap p y i)):=by
  rw [Schemes.fiber_mem,Schemes.fiber_mem,C.point,C.full]
  rfl
def arrow:actual q j x⟶actual p i y:=DeligneMarked.arrow w (fun z h=>(C.marked x y e z).mp h)
omit [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom] in
include C e in
theorem bound:Bound p y ↔ Bound q x:=by
  have z:Function.Surjective (w).left:=(w).left.surjective
  let t:=(w).left.isOpenEmbedding.isEmbedding.toHomeomorphOfSurjective z
  exact ⟨fun h=>t.isInducing.topologicalKrullDim_le.trans h,
    fun h=>t.symm.isInducing.topologicalKrullDim_le.trans h⟩
end Cartesian

end d80fib

/-!
## Comparison of the two Deligne filtrations by strict pullback
-/

section d80nat

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap inclusion fiber fiberMap)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open BoundaryCurveSystem (Bound structureAt steps Agrees Realizes)
open Schemes (fiberLift pr₁ pr₂ pullMap actual)
open BoundaryDeleting (through through_left through_right)
open BoundaryAffine (bijective)
variable {S X Y B E H:Schemes.Space}
  (p:X⟶S)(i:Y⟶X)(q:E⟶B)(j:H⟶E)(g:B⟶S)
variable [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom]
  [LocallyOfFiniteType X.hom][LocallyOfFiniteType E.hom][CompactSpace X.left][CompactSpace E.left]
  [IsSeparated p.left][IsSeparated q.left][IsClosedImmersion i.left][IsClosedImmersion j.left]
attribute [local instance] BoundaryCurveSystem.loc BoundaryCurveSystem.compact BoundaryCurveSystem.separated

namespace Cartesian
variable {p i q j g} (C:Cartesian p i q j g) (x:Point B)(y:Point S)(e:along g x=y)
local notation "u" => inclusion q x
local notation "v" => inclusion p y

local notation "w" => lift C x y e
local notation "a" => arrow C x y e
variable (k:ℕ)

theorem morphism (z:Bound p y)(t:Bound q x):
    (structureAt p i y z k).Maps (structureAt q j x t k) (pull k a):=
  DeligneCurves.natural w z t _ _ _ k

theorem identifies (z:Bound p y)(t:Function.Surjective (pull k a))(b:Bool)(n:ℤ):
    (steps p i k b n y).map (pull k a)=steps q j k b n x:=by
  have l:Bound q x:=(C.bound x y e).mp z
  obtain ⟨hf,hw⟩:=(C.morphism x y e k z l).identifies t n
  cases b
  · rw [BoundaryCurveSystem.weight _ _ _ z,BoundaryCurveSystem.weight _ _ _ l]
    exact hw
  rw [BoundaryCurveSystem.hodge _ _ _ z,BoundaryCurveSystem.hodge _ _ _ l]
  exact hf
end Cartesian

variable {D:Schemes.Space}[Smooth D.hom]{P Q:Pair D}
    {r:C(Point D,Point S)}{s:C(Point D,Point B)}(k:ℕ)
    (L:Link p i k P r)(M:Link q j k Q s)(N:BoundaryExcision.Comparison P Q)
variable {p i q j g k}
def Reads (C:Cartesian p i q j g)(h:∀x,along g (s x)=r x):Prop:=
  ∀x v,pull k (C.arrow _ _ (h x)) (L.dual x (N.e x v))=M.dual x v

theorem comap (C:Cartesian p i q j g)(h:∀x,along g (s x)=r x)
    (v:Reads L M N C h)(x:Point D)(u:Bound q (s x))(b:Bool)(n:ℤ):
    (M.copy (steps q j k b n) x).map (N.e x).toLinearMap=L.copy (steps p i k b n) x:=by
  let t:=pull k (C.arrow _ _ (h x))
  let e:=((L.dual x).symm.trans (N.e x).symm).trans (M.dual x)
  have eqn:t=e.toLinearMap:=by
    apply LinearMap.ext
    intro w
    obtain ⟨a,rfl⟩:=(L.dual x).surjective w
    obtain ⟨c,rfl⟩:=(N.e x).surjective a
    change t (L.dual x (N.e x c))=e (L.dual x (N.e x c))
    simpa only [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] using v x c
  have z:Bound p (r x):=(C.bound _ _ (h x)).mpr u
  have d:Function.Surjective t:=eqn.symm ▸ e.surjective
  have w:Function.Injective t:=eqn.symm ▸ e.injective
  have c:=(C.identifies _ _ (h x) k z d b n)
  ext y
  obtain ⟨a,rfl⟩:=(N.e x).surjective y
  constructor
  · rintro ⟨q',hq,e'⟩
    have r':q'=a:=(N.e x).injective e'
    subst q'
    obtain ⟨j',hj,p'⟩:=c.ge hq
    change L.dual x (N.e x a)∈steps p i k b n (r x)
    rw [w ((v x a).trans p'.symm)]
    exact hj
  exact fun hy=>⟨a,c.le ⟨_,hy,v x a⟩,rfl⟩

theorem transfer (C:Cartesian p i q j g)(h:∀x,along g (s x)=r x)
    (v:Reads L M N C h)(u:Realizes M):Realizes L:=by
  obtain ⟨l,b,U,hU,a⟩:=u
  let F:=PerversePeriods.canonical Q 0
  obtain ⟨T,hT,w⟩:=N.transfer U F (a 0 F).1
  refine ⟨l,b,T,fun x=>⟨(C.bound _ _ (h x)).mpr (hU x).1,fun n=>?_⟩,
    fun d D=>⟨(w d D).1,(w d D).2.mpr (a 0 F).2⟩⟩
  have q':Wt T n x=(Wt U n x).map (N.e x).toLinearMap:=by
    simp only [Wt,AdmissibleGraded.level,Submodule.map_iSup,BoundaryMixed.weights,MixedFlags.betti,hT.1]
  have z:=comap L M N C h v x (hU x).1
  obtain ⟨m,t⟩:=(hU x).2 n
  exact ⟨q'.trans ((congrArg _ m).trans (z false n)),(hT.2 n x).trans ((congrArg _ t).trans (z true n))⟩

end d80nat

end
end SharpPeriods.BoundaryCartesian
