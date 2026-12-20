module

public import PeriodBoundaryBranches.Theorem

@[expose] public section

/-!
# A generically finite étale cover carrying the simultaneous normalization
-/

namespace SharpPeriods.BoundarySpreadUnion

open Set Function Filter Topology DeligneKummer BoundarySpreading

set_option autoImplicit false

noncomputable section

/-!
## Lifting the full conductor and collision data of each branch
-/

section d56lift

open scoped Classical TensorProduct
open BoundaryAffine (T right)
open BoundaryAtlas (Data Branch)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}{M:Marks P m}
  {u:T A R E→ₐ[E]P.Ring}{I:Ideal R}(D:Branch I M u)
structure Lift (U:Base A E) where
  poles:Poles U.B n
  marks:Marks poles m
  v:T A R U.B →ₐ[U.B] poles.Ring
  branch:Branch I marks v
  conductor:BoundarySpreading.test U.f branch.c=D.c
  zero:∀r,v r=0 ↔ u (BoundarySpreading.test U.f r)=0
  eval:∀i r,U.f (marks.eval (v r) i)=M.eval (u (BoundarySpreading.test U.f r)) i

open BoundaryAffine (k marked)
open BoundarySpreading.Arrow (divides integral)
local notation "ι" => (Line.source ∘ (Arrow.L:Arrow M u→_))
local notation "F" => large ι
include D in
theorem marking_test (i:Fin (m+1)):
    ∀ᶠG in F, marked I G.L.marks G.v i ∨ ∃v∈I,IsUnit (G.L.marks.eval (k G.v v) i):=by
  rcases D.tests i with h|⟨r,hr,a⟩
  · refine .of_forall fun G=>.inl fun x hx=>G.L.source.inj ?_
    rw [G.L.eval,G.k_eq,h x hx,map_zero]
  filter_upwards [unit ι _ a.ne_zero] with G hu
  refine .inr ⟨r,hr,hu _ ?_⟩
  exact (G.L.eval _ _).trans (congrArg (fun x=>M.eval x i) (G.k_eq _))

theorem lift_arrow:∀ᶠG in F,Nonempty (Lift D G.L.source):=by
  have b':=Filter.eventually_all.mpr fun i=>marking_test D i
  obtain ⟨r,hr,hr'⟩:=D.small
  obtain ⟨t,ht⟩:=D.power
  have x:=divides (M:=M) (u:=u) _ _ hr'
  have y:=divides (M:=M) (u:=u) _ _ D.divides
  have z:=divides (M:=M) (u:=u) _ _ ht
  filter_upwards [b',x,y,z,integral (M:=M) D.c D.finite D.conductor,tensor ι D.c] with G hu hx hy hz hi hc
  obtain ⟨v,hv⟩:=hc
  obtain ⟨hu',ht'⟩:=hi v hv
  have e:G.L.φ (G.v v)=u D.c:=(G.eqn v).trans (congrArg u hv)
  let H:Branch I G.L.marks G.v:=⟨hu',v,ht',⟨r,hr,hx _ _ (G.k_eq _) e⟩,hy _ _ G.L.polynomial e,
    ⟨t,hz _ _ e (by rw [map_pow,G.L.polynomial])⟩,hu⟩
  refine ⟨⟨_,G.L.marks,G.v,H,hv,fun s=>?_,fun a s=>?_⟩⟩
  · rw [←G.eqn,map_eq_zero_iff G.L.φ G.L.inj]
  rw [G.L.eval,G.eqn]

theorem lift [Algebra.FiniteType ℂ R]:∀ᶠU:Base A E in large id,Nonempty (Lift D U):=by
  have e:=push Line.source Arrow.L _ (lift_arrow D)
  have w:∀ᶠL:Line A M in large Line.source,Nonempty (Lift D L.source):=by
    filter_upwards [arrows M u,e] with L hL eL
    obtain ⟨G,rfl⟩:=hL
    exact eL G rfl
  have b:=push id Line.source _ w
  filter_upwards [lines A M,b] with H hH eH
  obtain ⟨L,rfl⟩:=hH
  exact eH L rfl

end d56lift

/-!
## Simultaneous control of conductors and cross-component incidences
-/

section d56joint

open scoped Classical TensorProduct
open BoundaryAffine (T right)
open BoundaryAtlas (Data Branch)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
open BoundaryAtlas (Index val collision)
variable {ι:Type}{L:ι→BoundarySum.Line E}{u:∀i,T A R E→ₐ[E](L i).P.Ring}
variable {I:Ideal R}(D:Data I L u)
abbrev Joint (H:Base A E):=∀i,Lift (D.branch i) H
variable {D}
namespace Joint
variable {H:Base A E}(a:Joint D H)
abbrev model:ι→BoundarySum.Line H.B:=fun i=>⟨_,_,(a i).poles,(a i).marks⟩
abbrev map:∀i,T A R H.B →ₐ[H.B] (a.model i).P.Ring:=fun i=>(a i).v

theorem eval (l:Index L)(r:T A R H.B):
    H.f (val a.model a.map l r)=val L u l (BoundarySpreading.test H.f r):=(a l.1).eval l.2 r

theorem nil (h:Injective (BoundarySpreading.test (R:=R) H.f)):
    (⨅i,RingHom.ker (a.map i))≤(⊥:Ideal (T A R H.B)).radical:=by
  intro v hv
  have hd:BoundarySpreading.test H.f v∈⨅i,RingHom.ker (u i):=
    Ideal.mem_iInf.mpr fun i=>((a i).zero v).mp (Ideal.mem_iInf.mp hv i)
  obtain ⟨m,hm⟩:=D.nil hd
  exact ⟨m,h (show BoundarySpreading.test H.f (v^m)=BoundarySpreading.test H.f 0 by rw [map_zero,map_pow];exact hm)⟩

theorem avoids (i j:ι)(hp:i≠j):a.map j (a i).branch.c=0:=by
  apply ((a j).zero _).mpr
  rw [(a i).conductor]
  exact D.avoids i j hp
end Joint

variable (D)
theorem separates (i j:Index L):∀ᶠH:Base A E in large id,∀a:Joint D H,
    collision a.model a.map i j ∨ ∃v,IsUnit (val a.model a.map i v-val a.model a.map j v):=by
  rcases D.separates i j with h|⟨r,hr⟩
  · refine .of_forall fun H a=>.inl fun x=>H.inj ?_
    rw [a.eval,a.eval,h]
  filter_upwards [tensor (id:Base A E→_) r,unit (id:Base A E→_) _ hr.ne_zero] with H ht hu a
  obtain ⟨x,hx⟩:=ht
  refine .inr ⟨x,hu _ ?_⟩
  change H.f (_-_) = _
  change BoundarySpreading.test H.f x=r at hx
  rw [map_sub,a.eval,a.eval,hx]

variable [Fintype ι][Algebra.FiniteType ℂ R]
theorem assembled:∀ᶠH:Base A E in large id,Injective (BoundarySpreading.test (R:=R) H.f) →
    ∃a:Joint D H,Nonempty (Data I a.model a.map):=by
  have t:=Filter.eventually_all.mpr fun i=>lift (D.branch i)
  have v:=Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun j=>separates D i j
  filter_upwards [t,v] with H h g he
  let a:Joint D H:=fun i=>(h i).some
  exact ⟨a,⟨⟨fun i=>(a i).branch,a.nil he,a.avoids,fun i j=>g i j a⟩⟩⟩

end d56joint

/-!
## A finite algebraic lifting criterion over faithful test bases
-/

section d56spread

open scoped Classical TensorProduct
open BoundaryAffine (T right)
open BoundaryAtlas (Data Branch)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable (A R) (I:Ideal R)(B:Type)[CommRing B][Algebra ℂ B][Algebra A B][IsScalarTower ℂ A B]
def HasData:Prop:=∃(ι:Type)(_ :Fintype ι)(L:ι→BoundarySum.Line B)(u:∀i,T A R B→ₐ[B](L i).P.Ring),
    Nonempty (Data I L u)

variable {A R}[Algebra.FiniteType ℂ R]
theorem spread (h:BoundaryBranches.Presentation A R E I):
    ∃s:Finset E,∀U:Base A E,(s:Set E)⊆range U.f → Injective (BoundarySpreading.test (R:=R) U.f) → HasData A R I U.B:=by
  obtain ⟨ι,v,L,u,⟨D⟩⟩:=h
  let _:=v
  change ∀ᶠH:Base A E in large id,Injective (BoundarySpreading.test (R:=R) H.f) → HasData A R I H.B
  filter_upwards [assembled D] with U h he
  obtain ⟨a,t⟩:=h he
  exact ⟨ι,v,a.model,a.map,t⟩

end d56spread

/-!
## A generically finite étale cover carrying the simultaneous normalization
-/

section d56packet

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {C:Type}[CommRing C][Algebra A C][Algebra ℂ C][IsScalarTower ℂ A C]
   [Algebra C E][IsScalarTower A C E][IsScalarTower ℂ C E]
open BoundarySpreading (test)
open AlgebraicGeometry CategoryTheory
open scoped Schemes
open Schemes (affine specMap principal)
open BoundaryAffine (map)
open BoundaryAtlas (Ready)
open BoundaryStrata (lower lift_tensor)
variable [IsDomain C][Algebra (FractionRing C) E][IsScalarTower C (FractionRing C) E]
  [Algebra.IsAlgebraic (FractionRing C) E][Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R](I:Ideal R)

def On (s:C):=∃(_:Smooth (affine (Localization.Away s)).hom),Ready R (principal s≫map A C) I

theorem openAt (h:BoundaryBranches.Presentation A R E I):
    ∃r:C,r≠0 ∧ ∀s,r∣s → s≠0 → On (A:=A) I s:=by
  obtain ⟨w,hw⟩:=spread I h
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  have :Algebra.FiniteType ℂ (T A R C):=Algebra.FiniteType.trans (S:=C) inferInstance inferInstance
  have:=Algebra.FiniteType.isNoetherianRing ℂ (T A R C)
  obtain ⟨d,hd,hd'⟩:=BoundarySpreading.clear C (T A R C)
  obtain ⟨r,hr,e⟩:=BoundaryGeneric.packet (A:=C) w
  refine ⟨d*r,mul_ne_zero hd hr,fun s hs ht=>?_⟩
  obtain ⟨U⟩:=e s ((dvd_mul_left _ _).trans hs) ht
  let B:=U.U.B
  let L:=lower A U.U
  have hdv:IsUnit (algebraMap C B d):=by
    have eqn:U.f.comp (Schemes.localize s)=BoundaryAffine.inc C B:=by
      apply Schemes.spec_inj
      rw [Schemes.spec_comp]
      exact U.diagram
    change IsUnit (BoundaryAffine.inc C B d)
    rw [←eqn,AlgHom.comp_apply]
    exact (IsLocalization.Away.isUnit_of_dvd (S:=Localization.Away s) s ((dvd_mul_right _ _).trans hs)).map U.f
  have:=U.flat
  have v:=lift_tensor A R U.U (injects _ U.U.inj hd' hdv)
  obtain ⟨ι,a',_,_,⟨D⟩⟩:=hw L U.contains v
  let _:=a'
  have :Smooth (affine L.B).hom:=U.source
  have:=U.target
  let F:affine L.B ⟶ affine (Localization.Away s):=specMap U.f
  have :IsFinite F.left:=U.cover.finite
  have :AlgebraicGeometry.Etale F.left:=U.cover.etale
  have a:specMap U.f≫principal s≫map A C=map A L.B:=by
    rw [←Category.assoc,U.diagram]
    exact (Schemes.spec_comp _ _).symm
  exact ⟨U.target,BoundaryAtlas.ready (B:=L.B) (principal s≫map A C) F a U.cover.onto D⟩

end d56packet

end
end SharpPeriods.BoundarySpreadUnion
