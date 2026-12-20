module

public import PeriodBoundaryAgreement.Theorem

@[expose] public section

/-!
# Removing extra isolated marks from a family
-/

namespace SharpPeriods.BoundaryRebase

open Set Function Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
open BoundaryIntrinsic (Realized)
open BoundaryAgreement (Model Condition)
open BoundaryDeleting (Stable)
open BoundaryPinching (Arrow)
open BoundaryIsolated (Extra)
variable {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A]
variable (R)(g:S⟶affine A)(I J:Ideal R)

def model (a:Stable R g I):Model S where
  A:=A
  R:=R
  map:=g
  I:=I
  stable:=a

abbrev Extras:=∀x:Point S, Extra (BoundaryRecognition.mark R I (along g x))
    (BoundaryRecognition.mark R J (along g x))
variable (e:Extras R g I J)(a:Stable R g I)(b:Stable R g J)
local notation "M" => model R g I a
local notation "N" => model R g J b
local notation "H" => site R g I
local notation "U" => site R g J

omit [CompactSpace S.left][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A] in
include e in
theorem more (x:Point S):Extra (H x).marking (U x).marking:=by
  erw [BoundaryIntrinsic.marking,BoundaryIntrinsic.marking]
  exact e x

def selfArrow {X Y Z:Schemes.Space}(f:X⟶S)(i:Y⟶X)(j:Z⟶X)
    (h:∀x z,z.val∈(family f i).bundle.boundary x → (z:(family f i).bundle.space x).val∈(family f j).bundle.boundary x):
    Arrow (family f i) (family f j) where
  f _ z:=z
  continuous_total:=continuous_id
  maps:=h

omit [CompactSpace S.left][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A] in
theorem independent (x:Point S)(z:(family (p R g) (j R g I)).bundle.space x):
    ((H x).h z:Pt (Q R (along g x)))=(U x).h z:=by
  have :IsClosedImmersion (specMap (quot R (along g x))).left:=DeligneNormalization.cut_closed _
  exact Schemes.along_inj (specMap (quot R (along g x))) ((BoundaryIntrinsic.projection R g I x z).trans
    (BoundaryIntrinsic.projection R g J x z).symm)

def identity:Arrow (M).pair.space (N).pair.space:=selfArrow (p R g) (j R g I) (j R g J)
  (fun x z h=>((U x).marked z).mpr
    ((independent R g I J x z) ▸ (more R g I J e x).sub (((H x).marked z).mp h)))
local notation "f" => identity R g I J e a b

open Cycles in
private theorem comp_iso {A B C D:TopPair.{0}}(i:A≅B)(j:C≅D)(v:B⟶D)
    (h:IsIso ((integral 1).map v)):IsIso ((integral 1).map ((i.hom≫v)≫j.inv)):=by
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

theorem respects:Condition N M f:=by
  have p (x:Point S):BoundaryAgreement.Algebraic N M f x ∧ IsIso ((integral 1).map ((f).pair x)):=by
    let E:=more R g I J e x
    let i:=AlgHom.id ℂ (Q R (along g x))
    have he:along (specMap i)=id:=by
      funext v
      change v≫specMap (AlgHom.id _ _)=v
      rw [Schemes.spec_id,Category.comp_id]
    have u:DeligneRationalCurves.Valid i (H x).marking (U x).marking:=fun v hv=>by
      rw [he];exact E.sub hv
    have t (z:(family (p R g) (j R g I)).bundle.space x):(U x).h z=along (specMap i) ((H x).h z):=
      (independent R g I J x z).symm.trans (congrFun he ((H x).h z)).symm
    have v:=BoundaryAgreement.square N M f x i u t
    refine ⟨⟨i,u,v⟩,?_⟩
    have hi:DeligneRationalCurves.move i u=DeligneFiniteMarks.arrow E.sub:=by
      apply Cycles.Transport.pair_ext
      ext y
      exact congrFun he y
    have : IsIso ((integral 1).map (DeligneRationalCurves.move i u)):=by
      rw [hi];exact E.exact' 0
    have eqn:(f).pair x=((H x).iso.hom≫DeligneRationalCurves.move i u)≫(U x).iso.inv:=
      (Iso.eq_comp_inv (U x).iso).mpr v
    rw [eqn]
    exact comp_iso (H x).iso (U x).iso (DeligneRationalCurves.move i u) this
  exact ⟨fun x=>(p x).2,fun x=>(p x).1⟩

include e a in
theorem unmark (h:Realized R g J):Realized R g I:=by
  let b:=h.choose
  have hz:Model.Data (model R g J b):=Model.data _ h
  have t:Model.Data M:=fun x=>by
    have :Algebra.FiniteType ℂ (H x).R:=inferInstanceAs (Algebra.FiniteType ℂ (Q R (along g x)))
    exact (more R g I J e x).ready (BoundaryIntrinsic.closed R g I x) (hz x)
  exact (BoundaryAgreement.result _ _ _ hz t (respects R g I J e a b)).mp h

end
end SharpPeriods.BoundaryRebase
