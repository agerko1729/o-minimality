module

public import PeriodBoundarySpreading.Conductor

@[expose] public section

/-!
# A finite set of coefficients suffices for every flat subalgebra
-/

namespace SharpPeriods.BoundarySpreading

open Set Function Filter Topology DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Spreading unit tests for collisions and relative markings
-/

section d43distinct

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
variable (u:T A R E→ₐ[E]P.Ring)
open BoundaryAffine (k)
namespace Arrow
variable {M u}(H:Arrow M u)
local notation "F" => large (Line.source ∘ (L:Arrow M u→_))
local notation "b" => H.L.source
local notation "Q" => H.L.poles
open BoundaryAffine (Data collision marked)
local notation "ι" => (Line.source ∘ (L:Arrow M u→_))
variable {I:Ideal R}(D:Data I M u)

omit [Algebra ℂ R][IsScalarTower ℂ A R] in
theorem divides (a b':P.Ring)(e:a∣b'):
    ∀ᶠG in F,∀x y,G.L.φ x=a → G.L.φ y=b' → x∣y:=by
  obtain ⟨d,rfl⟩:=e
  filter_upwards [Line.lift (L:Arrow M u→_) d] with G h x y hx hy
  obtain ⟨r,hr⟩:=h
  exact ⟨r,G.L.inj (by rw [map_mul,hx,hr,hy])⟩

include D in
theorem collision_test (i j:Fin (m+1)):
    ∀ᶠG in F, collision G.L.marks G.v i j ∨ ∃x,IsUnit (G.L.marks.eval (G.v x) i-G.L.marks.eval (G.v x) j):=by
  rcases D.separates i j with h|⟨r,hr⟩
  · refine .of_forall fun G=>.inl fun x=>G.L.source.inj ?_
    rw [G.L.eval,G.L.eval,G.eqn,h]
  filter_upwards [tensor ι r,unit ι _ hr.ne_zero] with G ht hu
  obtain ⟨x,hx⟩:=ht
  refine .inr ⟨x,hu _ ?_⟩
  change G.L.source.f (_-_) = _
  have h:G.L.φ (G.v x)=u r:=(G.eqn _).trans (congrArg u hx)
  rw [map_sub,G.L.eval,G.L.eval,h]

include D in
theorem marking_test (i:Fin (m+1)):
    ∀ᶠG in F, marked I G.L.marks G.v i ∨ ∃v∈I,IsUnit (G.L.marks.eval (k G.v v) i):=by
  rcases D.tests i with h|⟨r,hr,a⟩
  · refine .of_forall fun G=>.inl fun x hx=>G.L.source.inj ?_
    rw [G.L.eval,G.k_eq,h x hx,map_zero]
  filter_upwards [unit ι _ a.ne_zero] with G hu
  refine .inr ⟨r,hr,hu _ ?_⟩
  exact (G.L.eval _ _).trans (congrArg (fun x=>M.eval x i) (G.k_eq _))

variable [IsDomain A][IsNoetherianRing R](j:Injective (algebraMap A E))
include D j in
theorem result:∀ᶠG in F,Module.Flat A G.L.source.B → Nonempty (Data I G.L.marks G.v):=by
  have a:=Filter.eventually_all.mpr fun i=>Filter.eventually_all.mpr fun l=>collision_test D i l
  have b':=Filter.eventually_all.mpr fun i=>marking_test D i
  obtain ⟨r,hr,hr'⟩:=D.small
  obtain ⟨t,ht⟩:=D.power
  have x:=divides (M:=M) (u:=u) _ _ hr'
  have y:=divides (M:=M) (u:=u) _ _ D.divides
  have z:=divides (M:=M) (u:=u) _ _ ht
  filter_upwards [a,b',x,y,z,nil (M:=M) j D.nil,integral (M:=M) D.c D.finite D.conductor,tensor ι D.c]
    with G hs hu hx hy hz hn hi hc hf
  obtain ⟨v,hv⟩:=hc
  obtain ⟨hu',ht'⟩:=hi v hv
  have e:G.L.φ (G.v v)=u D.c:=(G.eqn v).trans (congrArg u hv)
  exact ⟨⟨hu',hn hf,v,ht',⟨r,hr,hx _ _ (G.k_eq _) e⟩,hy _ _ G.L.polynomial e,
    ⟨t,hz _ _ e (by rw [map_pow,G.L.polynomial])⟩,hs,hu⟩⟩

end Arrow

end d43distinct

/-!
## A finite set of coefficients suffices for every flat subalgebra
-/

section d43result

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
variable [IsDomain A][Algebra.FiniteType ℂ R](I:Ideal R)
open BoundaryAffine (Data)

variable (A R)
def HasData (B:Type)[CommRing B][Algebra ℂ B][Algebra A B][IsScalarTower ℂ A B]:=
    ∃(n m:ℕ)(U:Poles B n)(V:Marks U m)(u:T A R B→ₐ[B]U.Ring),Nonempty (Data I V u)

variable {A R}
theorem spread (h:BoundaryParameter.Presentation A R E I)(hj:Injective (algebraMap A E)):
    ∃s:Finset E,∀U:Base A E,(s:Set E)⊆range U.f → Module.Flat A U.B → HasData A R I U.B:=by
  obtain ⟨p,t,U,V,v,⟨D⟩⟩:=h
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  have e:=push Line.source Arrow.L _ (Arrow.result D hj)
  have w:∀ᶠL:Line A V in large Line.source,Module.Flat A L.source.B → HasData A R I L.source.B:=by
    filter_upwards [arrows V v,e] with L hL eL hf
    obtain ⟨G,rfl⟩:=hL
    exact ⟨p,t,G.L.poles,G.L.marks,G.v,eL G rfl hf⟩
  have b:=push id Line.source _ w
  change ∀ᶠH:Base A E in large id,Module.Flat A H.B → HasData A R I H.B
  filter_upwards [lines A V,b] with H hH eH hf
  obtain ⟨L,rfl⟩:=hH
  exact eH L rfl hf

structure Claims : Prop where
  faithful : ∀(A R:Type)[CommRing A][CommRing R][IsDomain A][Algebra A R][IsNoetherianRing R],
    ∃c:A,c≠0 ∧ ∀(B E:Type)[CommRing B][CommRing E][Algebra A B][Algebra A E][Module.Flat A B]
      (f:B→ₐ[A]E),Injective f → IsUnit (algebraMap A B c) → Injective (test (R:=R) f)
  descent : ∀{A E R:Type}[CommRing A][Field E][CommRing R]
    [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
    [IsScalarTower ℂ A E][IsScalarTower ℂ A R][IsDomain A][Algebra.FiniteType ℂ R](I:Ideal R),
    BoundaryParameter.Presentation A R E I → Injective (algebraMap A E) →
    ∃s:Finset E,∀U:Base A E,(s:Set E)⊆range U.f → Module.Flat A U.B → HasData A R I U.B

theorem verified : Claims where
  faithful A R _ _ _ _ _:=by
    obtain ⟨c,hc,e⟩:=clear A R
    exact ⟨c,hc,fun _ _ _ _ _ _ _ j hj=>injects j hj e⟩
  descent:=@spread

end d43result

end
end SharpPeriods.BoundarySpreading
