module

public import PeriodBoundaryAffine.Conditions

@[expose] public section

/-!
# The kernel after specialization is the common fiber ideal
-/

namespace SharpPeriods.BoundaryAffine

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## A labeled moving normalization from algebraic data
-/

section d41present

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable {A R B}(I:Ideal R){n m:ℕ}{P:Poles B n}(M:Marks P m)(u:T A R B →ₐ[B]P.Ring)
variable {I M u}(D:Data I M u)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
namespace Data
variable [Smooth (affine B).hom]

abbrev arrow:=specMap (h u)≫second R g f e

omit [Smooth (affine B).hom] in
theorem projects:arrow (u:=u) g f e≫pr₁ (p R g) f≫pr₁ (map A R) g=specMap (k u):=by
  unfold arrow
  rw [Category.assoc,to_left]
  exact (Schemes.spec_comp _ _).symm

omit [Smooth (affine B).hom] in
theorem over_base:arrow (u:=u) g f e≫pr₂ (p R g) f=MarkedScheme.projection P:=by
  unfold arrow
  rw [Category.assoc,to_right]
  change specMap (h u) ≫ specMap (inc B _) = _
  rw [←Schemes.spec_comp]
  exact congrArg specMap (AlgHom.ext u.commutes)

def presentation:BoundaryCurves.Presentation M (pr₂ (p R g) f) (pullMap (p R g) f (j R g I)) where
  f:=arrow (u:=u) g f e
  closed:=by
    have :IsFinite (specMap (h u)).left:=(IsFinite.SpecMap_iff _).mpr D.finite
    change UniversallyClosed ((specMap (h u)).left ≫ (second R g f e).left)
    infer_instance
  over_base:=over_base (u:=u) g f e
  onto:=by
    have:=P.smooth
    have :Algebra.FiniteType ℂ P.Ring:=Algebra.FiniteType.trans (MarkedVariation.finite_base (B:=B)) inferInstance
    rw [arrow,Schemes.along_comp]
    exact (bijective _).2.comp (lying _ D.nil D.finite)
  marked:=marked I M u
  collision:=collision M u
  same x y hp:=by
    rw [arrow,Schemes.along_comp,comp_apply,comp_apply,(bijective _).1.eq_iff]
    have a:=D.same x y hp
    unfold BoundaryFamily.Mark at a
    rw [←hp] at a
    exact a
  picks x:=by
    rw [relative,show j R g I=pullMap (map A R) g (Schemes.cut I) from rfl,relative]
    have a:=congrArg (fun t=>along t x) (projects (u:=u) g f e)
    rw [Schemes.along_comp (arrow (u:=u) g f e), Schemes.along_comp (pr₁ (p R g) f),comp_apply,comp_apply] at a
    rw [a]
    exact D.picks x

abbrev cover:=(D.presentation g f e).cover

variable (x:Pt B)
abbrev y:=along g (along f x)
abbrev poly:= DeligneLineBase.poles P (atPt x)
abbrev z:=(DeligneLineBase.move P (atPt x)).comp (k u)
abbrev fiber := (Schemes.geometric (map A R) (Schemes.cut I) g).point (along f x)
abbrev down := ((Schemes.geometric (p R g) (j R g I) f).point x).trans (fiber (I:=I) g f x)

theorem down_eq (a:(model M).bundle.space x):
    (down (I:=I) g f x ((D.cover g f e).f x a)).val=specMap ((DeligneLineBetti.atPoint _ a).comp (z (u:=u) x)):=by
  let t:=MarkedScheme.lift M (MarkedScheme.insert M x a)
  have b:=congrArg (fun r=>along r t) (projects (u:=u) g f e)
  rw [Schemes.along_comp (arrow (u:=u) g f e), Schemes.along_comp (pr₁ (p R g) f),comp_apply,comp_apply] at b
  refine b.trans ?_
  have he:specMap ((DeligneLineBetti.atPoint _ a).comp (DeligneLineBase.move P (atPt x)))=t:=
    (congrArg specMap (BoundaryFamily.lift_eq M x a)).trans ((Schemes.affineHomeo _).apply_symm_apply _)
  rw [←he]
  exact (Schemes.spec_comp _ _).symm
end Data

end d41present

/-!
## The kernel after specialization is the common fiber ideal
-/

section d41ker

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable {A R B}(I:Ideal R){n m:ℕ}{P:Poles B n}(M:Marks P m)(u:T A R B →ₐ[B]P.Ring)
variable {I M u}(D:Data I M u)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
namespace Data
variable [Smooth (affine B).hom]
variable (x:Pt B)
local notation "y₀" => y g f x
local notation "V" => DeligneLineBase.poles P (atPt x)
local notation "q" => D.cover g f e
local notation "Q" => Fiber.Q R y₀
local notation "F" => z (u:=u) x
open DeligneLineBetti (atPoint)

include D e in
theorem ker:RingHom.ker F=Fiber.ideal R y₀:=by
  let d:(RelativeBetti.family (pr₂ (p R g) f) (pullMap (p R g) f (j R g I))).bundle.space x ≃ₜ Fiber.E R y₀:=
    down (I:=I) g f x
  have hd (a:(model M).bundle.space x):atPt (d ((q).f x a)).val=(atPoint V a).comp F:=by
    rw [show (d ((q).f x a)).val=_ from D.down_eq g f e x a]
    exact (Schemes.affineHomeo R).symm_apply_apply _
  ext r
  constructor
  · intro hr
    apply Ideal.mem_iInf.mpr
    intro t
    obtain ⟨v,rfl⟩:=d.surjective t
    obtain ⟨w,rfl⟩:=(q).onto x v
    change atPt (d ((q).f x w)).val r=0
    rw [hd,AlgHom.comp_apply,show F r=0 from hr,map_zero]
  intro hr
  change F r=0
  by_contra hn
  have he:=DeligneRationalCurves.roots V _ hn
  have hv (a:(model M).bundle.space x):atPoint V a (F r)=0:=by
    have t:=Ideal.mem_iInf.mp hr (d ((q).f x a))
    change atPt (d ((q).f x a)).val r=0 at t
    rw [hd] at t
    exact t
  obtain ⟨w,hw⟩:=((finite_range (V).a).union (he.image Subtype.val)).exists_notMem
  have h₁ : ∀i,w≠(V).a i:=fun i t=>hw (.inl ⟨i,t.symm⟩)
  exact hw (.inr ⟨⟨w,h₁⟩,hv _,rfl⟩)

def specialize: Q →ₐ[ℂ](V).Ring:=
  Ideal.Quotient.liftₐ (Fiber.ideal R y₀) F (fun _ h=>(D.ker g f e x).ge h)
theorem injective:Injective (D.specialize g f e x):=by
  intro a b eqn
  obtain ⟨z,rfl⟩:=Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
  apply Ideal.Quotient.eq.mpr
  rw [←D.ker g f e x]
  exact (map_sub F z v).trans (sub_eq_zero.mpr eqn)
end Data

end d41ker

end
end SharpPeriods.BoundaryAffine
