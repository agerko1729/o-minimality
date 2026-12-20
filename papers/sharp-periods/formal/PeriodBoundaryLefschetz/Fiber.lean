module

public import PeriodBoundaryLefschetz.Coefficients

@[expose] public section

/-!
# The same universal property for the geometric fiber over a field
-/

namespace SharpPeriods.BoundaryLefschetz

open Set Function Cardinal

set_option autoImplicit false

noncomputable section

/-!
## Universal property of a reduced affine fiber
-/

section d46fib

open scoped Classical TensorProduct
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc T right)
open BoundaryParameter (π reduced)
variable {A R E:Type}[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][IsScalarTower ℂ A R]

theorem kill {B D:Type}[CommRing B][CommRing D][IsReduced D](I:Ideal B)(f:B→+*D)
    (h:I≤RingHom.ker f):I.radical≤RingHom.ker f:=by
  rintro b ⟨k,hk⟩
  exact IsNilpotent.eq_zero ⟨k,(map_pow f b k).symm.trans (h hk)⟩

structure Reduced {U:Type}[CommRing U][Algebra E U](t:A→ₐ[ℂ]E)(i:R→+*U):Prop where
  red:IsReduced U
  base:∀a,i (algebraMap A R a)=algebraMap E U (t a)
  lift:∀(D:Type)[CommRing D][IsReduced D](b:E→+*D)(c:R→+*D),
    (∀a,c (algebraMap A R a)=b (t a)) →
    ∃g:U→+*D,(∀u,g (algebraMap E U u)=b u) ∧ ∀v,g (i v)=c v
  uniq:∀(D:Type)[CommRing D](f g:U→+*D),
    (∀u,f (algebraMap E U u)=g (algebraMap E U u)) → (∀v,f (i v)=g (i v)) → f=g

variable (R)
open BoundaryAffine.Fiber (ideal quot Q)
theorem point [Algebra.FiniteType ℂ R](x:Pt A):Reduced (atPt x) (quot R x).toRingHom where
  red:=(Ideal.isRadical_iff_quotient_reduced _).mp (by
    rw [BoundaryAffine.Fiber.radical]
    apply Ideal.radical_isRadical)
  base:=BoundaryAffine.Fiber.constant R x
  lift D _ _ b c e:=by
    have hk:ideal R x ≤ RingHom.ker c:=by
      rw [BoundaryAffine.Fiber.radical]
      apply kill _ c
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change c (algebraMap A R a)=0
      rw [e,show atPt x a=0 from ha,map_zero]
    let f:=Ideal.Quotient.lift _ c (fun _ h=>hk h)
    refine ⟨f,fun u=>?_,fun _=>rfl⟩
    change c (algebraMap ℂ R u)=b u
    rw [IsScalarTower.algebraMap_apply ℂ A R,e,(atPt x).commutes]
    rfl
  uniq D _ f g _ h:=by
    apply RingHom.ext
    intro a
    obtain ⟨z,rfl⟩:=Ideal.Quotient.mk_surjective a
    exact h z

end d46fib

/-!
## The same universal property for the geometric fiber over a field
-/

section d46field

open scoped Classical TensorProduct
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc T right)
open BoundaryParameter (π reduced)
variable {A R E:Type}[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][IsScalarTower ℂ A R]

open CategoryTheory
variable (A R E)[Algebra A E][IsScalarTower ℂ A E]
abbrev restrictR : R→+*reduced A R E:=(π A R E).toRingHom.comp (right A R E).toRingHom

theorem geometric:Reduced (inc A E) (restrictR A R E):=by
  let P:=CommRingCat.isPushout_tensorProduct A E R
  let j:=π A R E
  let t:E→+*T A R E:=Algebra.TensorProduct.includeLeftRingHom
  let r: R→+*T A R E:=(right A R E).toRingHom
  have left (y:E):j (t y)=algebraMap E (reduced A R E) y:=j.commutes y
  refine ⟨(Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _),?_,?_,?_⟩
  · intro a
    rw [←left]
    exact congrArg j (ConcreteCategory.congr_hom P.w.symm a)
  · intro D _ _ b c e
    let f:=CommRingCat.ofHom b
    let g:=CommRingCat.ofHom c
    have comm:CommRingCat.ofHom (algebraMap A E) ≫ f=CommRingCat.ofHom (algebraMap A R) ≫ g:=by
      ext a
      exact (e a).symm
    let k: T A R E→+*D:=(P.desc f g comm).hom
    refine ⟨Ideal.Quotient.lift _ k (fun _ h=>kill ⊥ k bot_le h),fun z=>?_,fun v=>?_⟩
    · rw [←left]
      exact ConcreteCategory.congr_hom (P.inl_desc f g comm) z
    exact ConcreteCategory.congr_hom (P.inr_desc f g comm) v
  · intro D _ f g hf hg
    have eqn:CommRingCat.ofHom (f.comp j.toRingHom)=CommRingCat.ofHom (g.comp j.toRingHom):=by
      apply P.hom_ext
      · ext y
        change f (j (t y))=g (j (t y))
        rw [left,hf]
      ext y
      exact hg y
    apply RingHom.ext
    intro z
    obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective z
    exact ConcreteCategory.congr_hom eqn v

end d46field

end
end SharpPeriods.BoundaryLefschetz
