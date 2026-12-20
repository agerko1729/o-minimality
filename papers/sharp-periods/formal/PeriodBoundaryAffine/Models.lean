module

public import PeriodBoundaryAffine.Presentation

@[expose] public section

/-!
# Concrete finite birational models on the reduced fibers
-/

namespace SharpPeriods.BoundaryAffine

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Finiteness and the conductor in the reduced fibers
-/

section d41orig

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
local notation "t" => DeligneLineBase.move P (atPt x)
local notation "s" => D.specialize g f e x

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
    exact (s).range.mul_mem ((s).range.algebraMap_mem _) ⟨Fiber.quot R y₀ v,rfl⟩

def convert : T A R B→ₐ[ℂ]Q:=(AlgEquiv.ofInjective s (D.injective g f e x)).symm.toAlgHom.comp
  (((t).comp (h u)).codRestrict _ (D.image g f e x))
theorem convert_eq (v:T A R B):s (D.convert g f e x v)=t (u v):=
  congrArg Subtype.val ((AlgEquiv.ofInjective s (D.injective g f e x)).apply_symm_apply
    (⟨_,D.image g f e x v⟩:(s).range))
theorem compact : (s).toRingHom.Finite:=by
  have h': (s).toRingHom.comp (D.convert g f e x).toRingHom=(t).toRingHom.comp u.toRingHom:=
    RingHom.ext (D.convert_eq g f e x)
  apply RingHom.Finite.of_comp_finite (f:=(D.convert g f e x).toRingHom)
  rw [h']
  exact (RingHom.Finite.of_surjective _ (BoundaryFamily.line P _).1).comp D.finite

abbrev element:=D.convert g f e x D.c
theorem multiple (v:(V).Ring): ∃b:Q,s b=s (D.element g f e x)*v:=by
  obtain ⟨w,rfl⟩:=(BoundaryFamily.line P (atPt x)).1 v
  obtain ⟨b,hb⟩:=D.conductor w
  exact ⟨D.convert g f e x b,by rw [convert_eq,element,convert_eq,hb,map_mul]⟩
theorem roots (w:(model M).bundle.space x):
    atPoint V w (s (D.element g f e x))=0 ↔ w∈MarkedLine.marks ((model M).a x) ((model M).b x):=by
  rw [element,convert_eq,←AlgHom.comp_apply,BoundaryFamily.lift_eq M x w,D.hits]
  unfold BoundaryFamily.Mark
  rw [MarkedScheme.coord_lift,MarkedScheme.base_lift]
  rfl
theorem nonzero:D.element g f e x≠0:=by
  intro eqn
  obtain ⟨w,hw⟩:=((finite_range ((model M).a x)).union (finite_range ((model M).b x))).exists_notMem
  let a:(model M).bundle.space x:=⟨w,fun v h=>hw (.inl ⟨v,h.symm⟩)⟩
  obtain ⟨v,h⟩:=(D.roots g f e x a).mp (by rw [eqn,map_zero,map_zero])
  exact hw (.inr ⟨v,h.symm⟩)
end Data

end d41orig

/-!
## Concrete finite birational models on the reduced fibers
-/

section d41site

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
local notation "t" => DeligneLineBase.move P (atPt x)
local notation "s" => D.specialize g f e x

abbrev ideal:=Ideal.span {D.element g f e x}
theorem normalizes:DeligneNormalization.Normalizes s:=
  ⟨D.injective _ _ _ _,D.compact _ _ _ _,fun v=>by
    obtain ⟨r,hr⟩:=D.multiple g f e x v
    exact ⟨_,r,D.nonzero g f e x,hr.symm⟩⟩

theorem covers:DeligneNormalization.Covers s (D.ideal g f e x):=by
  have hv:D.element g f e x∈DeligneNormalization.conductor s:=D.multiple g f e x
  intro w hw
  exact (Ideal.span_singleton_le_iff_mem _).mpr (show D.element g f e x∈RingHom.ker w from hw hv)

theorem support (w:(model M).bundle.space x):
    (atPoint V w).comp s∈AffineRings.V (D.ideal g f e x) ↔
      w∈MarkedLine.marks ((model M).a x) ((model M).b x):=
  (Ideal.span_singleton_le_iff_mem (RingHom.ker ((atPoint V w).comp s))).trans (D.roots g f e x w)

variable [Smooth S.hom]
def actual:BoundaryRational.Model (f:=f) (x:=x) q (site R g I (along f x)) where
  data:=
    {I:=D.ideal g f e x
     f:=s
     normalizes:=D.normalizes _ _ _ _
     covers:=D.covers _ _ _ _
     support:=D.support _ _ _ _
     h:=(down (I:=I) g f x).trans (Fiber.homeo R y₀).symm
     commutes w:=by
       apply (Fiber.homeo R y₀).injective
       change (Fiber.homeo R y₀) ((Fiber.homeo R y₀).symm _)=_
       refine ((Fiber.homeo R y₀).apply_symm_apply _).trans ?_
       apply Subtype.ext
       refine (D.down_eq g f e x w).trans ?_
       change _=specMap ((atPoint V w).comp s) ≫ specMap (Fiber.quot R y₀)
       rw [←Schemes.spec_comp]
       rfl}
  coordinates:=rfl

theorem covered : BoundaryRational.Covered q (site R g I):=fun z=>⟨D.actual g f e z⟩
end Data

end d41site

end
end SharpPeriods.BoundaryAffine
