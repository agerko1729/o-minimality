module

public import PeriodBoundaryGeneric.Theorem

@[expose] public section

/-!
# Flatness is needed only over the restricted base
-/

namespace SharpPeriods.BoundaryStrata

open Set Function Filter Topology DeligneKummer BoundarySpreading

set_option autoImplicit false

noncomputable section

/-!
## Detection in a field test after a possibly nondominant base change
-/

section d45nil

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
variable (u:T A R E→ₐ[E]P.Ring)
open BoundaryAffine (k)
namespace Extension
open BoundarySpreading.Arrow
variable {M u}(H:Arrow M u)
local notation "F" => large (Line.source ∘ (L:Arrow M u→_))
local notation "b" => H.L.source
local notation "Q" => H.L.poles
open BoundaryAffine (Data collision marked)
local notation "ι" => (Line.source ∘ (L:Arrow M u→_))
variable {I:Ideal R}(D:Data I M u)

include D in
theorem nil (G:Arrow M u)(hg:Injective G.embed):RingHom.ker G.v≤(⊥:Ideal (T A R G.L.source.B)).radical:=by
  intro v hv
  have h:u (G.embed v)=0:=(G.eqn v).symm.trans (by rw [show G.v v=0 from hv,map_zero])
  obtain ⟨j,hj⟩:=D.nil h
  exact ⟨j,hg (show G.embed (v^j)=G.embed 0 by rw [map_zero,map_pow];exact hj)⟩

include D in
theorem result:∀ᶠG in F,Injective G.embed → Nonempty (Data I G.L.marks G.v):=by
  have a:=Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun l=>collision_test D i l
  have b':=Filter.eventually_all.mpr fun i=>marking_test D i
  obtain ⟨r,hr,hr'⟩:=D.small
  obtain ⟨t,ht⟩:=D.power
  have x:=divides (M:=M) (u:=u) _ _ hr'
  have y:=divides (M:=M) (u:=u) _ _ D.divides
  have z:=divides (M:=M) (u:=u) _ _ ht
  filter_upwards [a,b',x,y,z,integral (M:=M) D.c D.finite D.conductor,tensor ι D.c]
    with G hs hu hx hy hz hi hc hf
  obtain ⟨v,hv⟩:=hc
  obtain ⟨hu',ht'⟩:=hi v hv
  have e:G.L.φ (G.v v)=u D.c:=(G.eqn v).trans (congrArg u hv)
  exact ⟨⟨hu',nil D G hf,v,ht',⟨r,hr,hx _ _ (G.k_eq _) e⟩,hy _ _ G.L.polynomial e,
    ⟨t,hz _ _ e (by rw [map_pow,G.L.polynomial])⟩,hs,hu⟩⟩

end Extension

end d45nil

/-!
## A finite set of coefficients suffices for any faithful extension
-/

section d45spread

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
variable [Algebra.FiniteType ℂ R](I:Ideal R)
open BoundaryAffine (Data)
theorem spread (h:BoundaryParameter.Presentation A R E I):
    ∃s:Finset E,∀U:Base A E,(s:Set E)⊆range U.f → Injective (BoundarySpreading.test (R:=R) U.f) → HasData A R I U.B:=by
  obtain ⟨p,t,U,V,v,⟨D⟩⟩:=h
  have e:=push Line.source Arrow.L _ (Extension.result D)
  have w:∀ᶠL:Line A V in large Line.source,Injective (BoundarySpreading.test (R:=R) L.source.f) → HasData A R I L.source.B:=by
    filter_upwards [arrows V v,e] with L hL eL hf
    obtain ⟨G,rfl⟩:=hL
    exact ⟨p,t,G.L.poles,G.L.marks,G.v,eL G rfl hf⟩
  have b:=push id Line.source _ w
  change ∀ᶠH:Base A E in large id,Injective (BoundarySpreading.test (R:=R) H.f) → HasData A R I H.B
  filter_upwards [lines A V,b] with H hH eH hf
  obtain ⟨L,rfl⟩:=hH
  exact eH L rfl hf

end d45spread

/-!
## Flatness is needed only over the restricted base
-/

section d45tensor

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {C:Type}[CommRing C][Algebra A C][Algebra ℂ C][IsScalarTower ℂ A C]
   [Algebra C E][IsScalarTower A C E][IsScalarTower ℂ C E]
open BoundarySpreading (test)

variable (A)(U:Base C E)
abbrev lowerA : Algebra A U.B:=((algebraMap C U.B).comp (algebraMap A C)).toAlgebra
def lower : Base A E:=by
  let _:=lowerA A U
  have :IsScalarTower A C U.B:=IsScalarTower.of_algebraMap_eq fun _=>rfl
  have :IsScalarTower ℂ A U.B:=IsScalarTower.of_algebraMap_eq fun x=>by
    rw [IsScalarTower.algebraMap_apply ℂ C U.B x,IsScalarTower.algebraMap_apply ℂ A C x]
    rfl
  exact {B:=U.B,f:=U.f.restrictScalars A,inj:=U.inj}

variable (R)
omit [Algebra ℂ E] [Algebra ℂ R] [IsScalarTower ℂ A E] [IsScalarTower ℂ A R] [IsScalarTower ℂ C E] in
theorem lift_tensor (h:Injective (BoundarySpreading.test (R:=T A R C) U.f)):
    Injective (BoundarySpreading.test (R:=R) (lower A U).f):=by
  let _:=lowerA A U
  have :IsScalarTower A C U.B:=IsScalarTower.of_algebraMap_eq fun _=>rfl
  let e:=Algebra.TensorProduct.cancelBaseChange A C U.B U.B R
  let t:=Algebra.TensorProduct.cancelBaseChange A C E E R
  let p:=BoundarySpreading.test (R:=R) (U.f.restrictScalars A)
  let q:=BoundarySpreading.test (R:=T A R C) U.f
  have key (x:T A R U.B):p x=t (q (e.symm x)):=by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb=>rw [map_add,map_add,map_add,map_add,ha,hb]
    | tmul a b=>
      have d:e.symm (a ⊗ₜ[A] b)=a ⊗ₜ[C] ((1:C) ⊗ₜ[A] b):=by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply,Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
      rw [d,show q _ =(U.f a) ⊗ₜ[C] ((1:C) ⊗ₜ[A] b) from rfl,Algebra.TensorProduct.cancelBaseChange_tmul,one_smul]
      rfl
  exact fun x y he=> e.symm.injective (h (t.injective ((key _).symm.trans (he.trans (key _)))))

end d45tensor

end
end SharpPeriods.BoundaryStrata
