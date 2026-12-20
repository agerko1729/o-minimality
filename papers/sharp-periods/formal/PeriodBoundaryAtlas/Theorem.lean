module

public import PeriodBoundaryAtlas.Pinching
public import PeriodBoundaryUnion.Theorem

@[expose] public section

/-!
# Admissibility for the original pair of affine varieties
-/

namespace SharpPeriods.BoundaryAtlas

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## The reduced fiber is detected on all specialized components
-/

section d54ker

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
open BoundaryComponents (Label models put line dot domain)
open BoundarySum (Line)
variable {ι:Type}(I:Ideal R)(L:ι→Line B)
variable (u:∀k,T A R B →ₐ[B](L k).P.Ring)

open Branch (point fiber)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
local notation "b" => pr₂ (p R g) f
local notation "l" => pullMap (p R g) f (j R g I)
local notation "F" => models L
open BoundaryAffine (site)
open BoundaryAffine.Data (down y z)
open DeligneLineBetti (atPoint)
variable {I L u}(D:Data I L u)
namespace Data
variable [Fintype ι][Smooth (affine B).hom][TopologicalSpace ι][DiscreteTopology ι](x:Pt B)
local notation "y₀" => y g f x
local notation "Q" => BoundaryAffine.Fiber.Q R y₀
local notation "q" => D.cover g f e
local notation "d" => down (I:=I) g f x
abbrev V (a:ι):=DeligneLineBase.poles (L a).P (atPt x)
abbrev probe (a:ι):=z (u:=u a) x

theorem down_eq (i:ι)(a:line F x i):
    ((d) ((q).f x (put F x i a))).val=specMap ((atPoint (V (L:=L) x i) a).comp (probe (u:=u) x i)):=by
  let t:=point (L i).M x a
  have h₁:=congrArg (fun r=>along r t) (projects (u:=u i) g f e)
  rw [Schemes.along_comp (arrow (u:=u i) g f e), Schemes.along_comp (pr₁ (p R g) f),comp_apply,comp_apply] at h₁
  refine h₁.trans ?_
  have he:specMap ((atPoint _ a).comp (DeligneLineBase.move (L i).P (atPt x)))=t:=
    (congrArg specMap (BoundaryFamily.lift_eq (L i).M x a)).trans ((Schemes.affineHomeo _).apply_symm_apply _)
  rw [←he]
  exact (Schemes.spec_comp _ _).symm

include D e in
theorem kernel:(⨅i,RingHom.ker (probe (u:=u) x i))=BoundaryAffine.Fiber.ideal R y₀:=by
  have hd (i:ι)(a:line F x i):atPt ((d) ((q).f x (put F x i a))).val=(atPoint _ a).comp (probe (u:=u) x i):=by
    rw [D.down_eq]
    exact (Schemes.affineHomeo R).symm_apply_apply _
  ext r
  constructor
  · intro hr
    apply Ideal.mem_iInf.mpr
    intro t
    obtain ⟨v,rfl⟩:=(d).surjective t
    obtain ⟨⟨⟨i,w⟩,hw⟩,rfl⟩:=(q).onto x v
    change atPt ((d) ((q).f x (put F x i ⟨w,hw⟩))).val r=0
    rw [hd,AlgHom.comp_apply,show probe (u:=u) x i r=0 from Ideal.mem_iInf.mp hr i,map_zero]
  intro hr
  refine Ideal.mem_iInf.mpr fun i=>?_
  change probe (u:=u) x i r=0
  by_contra hn
  let V':=V (L:=L) x i
  have he:=DeligneRationalCurves.roots V' _ hn
  have hv (a:line F x i):atPoint V' a (probe (u:=u) x i r)=0:=by
    have t:=Ideal.mem_iInf.mp hr ((d) ((q).f x (put F x i a)))
    change atPt ((d) ((q).f x (put F x i a))).val r=0 at t
    rw [hd] at t
    exact t
  obtain ⟨w,hw⟩:=((finite_range V'.a).union (he.image Subtype.val)).exists_notMem
  have h₂ : ∀a,w≠V'.a a:=fun a t=>hw (.inl ⟨a,t.symm⟩)
  exact hw (.inr ⟨⟨w,h₂⟩,hv _,rfl⟩)

def specialize (a:ι): Q →ₐ[ℂ](V (L:=L) x a).Ring:=
  Ideal.Quotient.liftₐ (BoundaryAffine.Fiber.ideal R y₀) (probe (u:=u) x a)
    (fun _ h'=>Ideal.mem_iInf.mp ((D.kernel g f e x).ge h') a)

theorem reduced (v:Q)(hv:∀a,D.specialize g f e x a v=0):v=0:=by
  obtain ⟨w,rfl⟩:=Ideal.Quotient.mk_surjective v
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [←D.kernel g f e x]
  exact Ideal.mem_iInf.mpr hv
end Data

end d54ker

/-!
## Each specialized map normalizes its closed image
-/

section d54bir

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable (I:Ideal R){n m:ℕ}{P:Poles B n}(M:Marks P m)(u:T A R B →ₐ[B]P.Ring)
open DeligneLineBetti (atPoint)
open BoundaryAffine.Data (z)
variable {I M u}(D:Branch I M u)(x:Pt B)
local notation "V" => DeligneLineBase.poles P (atPt x)
local notation "F" => z (u:=u) x
local notation "t" => DeligneLineBase.move P (atPt x)
variable {Q:Type}[CommRing Q][Algebra ℂ Q](s:Q→ₐ[ℂ](DeligneLineBase.poles P (atPt x)).Ring)
  (hi:Injective s)(ha:∀v:R,z (u:=u) x v∈s.range)
namespace Branch
include ha in
theorem image (v:T A R B):t (u v)∈(s).range:=by
  induction v using TensorProduct.inductionOn with
  | add a b ha hb=>rw [map_add,map_add];exact (s).range.add_mem ha hb
  | tmul a v=>
    have eqn:a ⊗ₜ[A] v=a • right A R B v:=by
      change _=a • (1:B) ⊗ₜ[A] v
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [eqn,map_smul,Algebra.smul_def,map_mul]
    change t (P.c a)*F v ∈_
    rw [DeligneLineBase.move_c]
    exact (s).range.mul_mem ((s).range.algebraMap_mem _) (ha v)

def convert : T A R B→ₐ[ℂ]Q:=(AlgEquiv.ofInjective s hi).symm.toAlgHom.comp
  (((t).comp (h u)).codRestrict _ (image x s ha))
theorem convert_eq (v:T A R B):s (convert x s hi ha v)=t (u v):=
  congrArg Subtype.val ((AlgEquiv.ofInjective s hi).apply_symm_apply
    (⟨_,image x s ha v⟩:(s).range))
include D hi ha in
theorem compact : (s).toRingHom.Finite:=by
  have h': (s).toRingHom.comp (convert x s hi ha).toRingHom=(t).toRingHom.comp u.toRingHom:=
    RingHom.ext (convert_eq x s hi ha)
  apply RingHom.Finite.of_comp_finite (f:=(convert x s hi ha).toRingHom)
  rw [h']
  exact (RingHom.Finite.of_surjective _ (BoundaryFamily.line P _).1).comp D.finite

abbrev element:=convert x s hi ha D.c
theorem multiple (v:(V).Ring): ∃b:Q,s b=s (D.element x s hi ha)*v:=by
  obtain ⟨w,rfl⟩:=(BoundaryFamily.line P (atPt x)).1 v
  obtain ⟨b,hb⟩:=D.conductor w
  exact ⟨convert x s hi ha b,by rw [convert_eq,element,convert_eq,hb,map_mul]⟩
theorem roots (w:(model M).bundle.space x):
    atPoint V w (s (D.element x s hi ha))=0 ↔ w∈MarkedLine.marks ((model M).a x) ((model M).b x):=by
  rw [element,convert_eq,←AlgHom.comp_apply,BoundaryFamily.lift_eq M x w,D.hits]
  unfold BoundaryFamily.Mark
  rw [MarkedScheme.coord_lift,MarkedScheme.base_lift]
  rfl
theorem nonzero:D.element x s hi ha≠0:=by
  intro eqn
  obtain ⟨w,hw⟩:=((finite_range ((model M).a x)).union (finite_range ((model M).b x))).exists_notMem
  let a:(model M).bundle.space x:=⟨w,fun v h=>hw (.inl ⟨v,h.symm⟩)⟩
  obtain ⟨v,h⟩:=(D.roots x s hi ha a).mp (by rw [eqn,map_zero,map_zero])
  exact hw (.inr ⟨v,h.symm⟩)

include D hi ha in
theorem normalizes:DeligneNormalization.Normalizes s:=
  ⟨hi,D.compact x s hi ha,fun v=>by
    obtain ⟨r,hr⟩:=D.multiple x s hi ha v
    exact ⟨_,r,D.nonzero x s hi ha,hr.symm⟩⟩
end Branch

end d54bir

/-!
## Actual normalization models in every fiber
-/

section d54act

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
open BoundaryComponents (Label models put line dot domain)
open BoundarySum (Line)
variable {ι:Type}(I:Ideal R)(L:ι→Line B)
variable (u:∀k,T A R B →ₐ[B](L k).P.Ring)

open Branch (point fiber)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
local notation "b" => pr₂ (p R g) f
local notation "l" => pullMap (p R g) f (j R g I)
local notation "F" => models L
open BoundaryAffine (site)
open BoundaryAffine.Data (down y z)
open DeligneLineBetti (atPoint)
variable {I L u}(D:Data I L u)
namespace Data
variable [Fintype ι][Smooth (affine B).hom][TopologicalSpace ι][DiscreteTopology ι](x:Pt B)
local notation "y₀" => y g f x
local notation "Q" => BoundaryAffine.Fiber.Q R y₀
local notation "q" => D.cover g f e
local notation "d" => down (I:=I) g f x
variable [Smooth S.hom][Algebra.FiniteType ℂ R]
local notation "H" => site R g I (along f x)
open BoundaryUnion (Birational)
omit [Algebra.FiniteType ℂ R] in
theorem birational (a:ι):Birational (BoundaryUnion.probe (L:=L) x H a (D.specialize g f e x a)):=by
  let F':=D.specialize g f e x a
  let J:=RingHom.ker F'
  let s:=Ideal.Quotient.liftₐ J F' (fun _ h'=>h')
  have hi:Injective s:=by
    intro r v he
    obtain ⟨r,rfl⟩:=Ideal.Quotient.mk_surjective r
    obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective v
    apply Ideal.Quotient.eq.mpr
    exact (map_sub F' r v).trans (sub_eq_zero.mpr he)
  exact (D.branch a).normalizes x s hi (fun v=>⟨Ideal.Quotient.mk J (BoundaryAffine.Fiber.quot R y₀ v),rfl⟩)

def actual:BoundaryUnion.Model q x H where
  z:=D.specialize g f e x
  reduced v hv:=by rw [D.reduced g f e x v hv];exact IsNilpotent.zero
  finite:=inferInstanceAs (Algebra.FiniteType ℂ Q)
  birational:=D.birational g f e x
  comm a w:=by
    apply (BoundaryAffine.Fiber.homeo R y₀).injective
    change (BoundaryAffine.Fiber.homeo R y₀) ((BoundaryAffine.Fiber.homeo R y₀).symm _)=_
    refine ((BoundaryAffine.Fiber.homeo R y₀).apply_symm_apply _).trans ?_
    apply Subtype.ext
    refine (D.down_eq g f e x a w).trans ?_
    change _=specMap ((atPoint (V (L:=L) x a) w).comp (D.specialize g f e x a)) ≫ specMap (BoundaryAffine.Fiber.quot R y₀)
    rw [←Schemes.spec_comp]
    rfl

theorem covered:BoundaryUnion.Covered q (site R g I):=fun t=>⟨D.actual g f e t⟩
end Data

end d54act

/-!
## Admissibility for the original pair of affine varieties
-/

section d54ready

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
open BoundaryAffine (site pair Product System)
variable {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R]
  (g:S⟶affine A)(I:Ideal R)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open GeometricPeriods
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open MarkedWeights (centers)
variable (R)

def Ready : Prop:=∃(a:Product R g I)(U:System R g I a),
    (∀d (D:PerversePeriods.Realization (pair R g I a) d),MixedFlags.Accepted U D ∧ Both U D) ∧
    ∀y,∃r:BoundaryCanonical.Ready (site R g I y).marking,∀k:ℤ,
      level (weights U y) centers k=BoundaryUnion.W r k ∧ U.G k y=BoundaryUnion.G r k

variable {ι:Type}[Fintype ι]{R I}{L:ι→BoundarySum.Line B}{u:∀i,T A R B →ₐ[B](L i).P.Ring}
  (f:affine B⟶S)(e:f≫g=map A B)[Smooth (affine B).hom][IsProper f.left]
  [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)(D:Data I L u)

include hs D e in
theorem ready:Ready R g I:=by
  let _ : TopologicalSpace ι:=⊥
  let _ : DiscreteTopology ι:=⟨rfl⟩
  let q:=D.cover g f e
  have h':=D.covered g f e
  have H:=BoundaryUnion.result q hs h'
  exact ⟨H.product,BoundaryUnion.system q hs h',H.admissible,H.intrinsic⟩

def Claims : Prop:=∀ {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
    [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
    {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R]
    (g:S⟶affine A){I:Ideal R}{ι:Type}[Fintype ι]{L:ι→BoundarySum.Line B}{u:∀i,T A R B →ₐ[B](L i).P.Ring}
    (f:affine B⟶S),f≫g=map A B → ∀[Smooth (affine B).hom][IsProper f.left][AlgebraicGeometry.Etale f.left],
      Function.Surjective f.left → Data I L u → Ready R g I

theorem verified:Claims:=@ready

end d54ready

end
end SharpPeriods.BoundaryAtlas
