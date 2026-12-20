module

public import PeriodBoundarySpreading.Morphism

@[expose] public section

/-!
# Spreading all multiplication matrices and denominators
-/

namespace SharpPeriods.BoundarySpreading

open Set Function Filter Topology DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Finite tests for a conductor and a module spanning family
-/

section d43span

open scoped Classical
namespace Finite
variable {B S:Type}[CommRing B][CommRing S][Algebra B S]{n m:ℕ}
  (P:Poles B n)(u:S→ₐ[B]P.Ring)
def gen:Option (Fin n)→P.Ring:=fun j=>j.elim P.t P.u
variable (w:Fin m→P.Ring)
def span (x:P.Ring):=∃c:Fin m→S,∑i,u (c i)*w i=x
def Conducts (a:S):=∀x:P.Ring,∃b,u b=u a*x

theorem basis (h:u.toRingHom.Finite):∃l:ℕ,∃v:Fin l→P.Ring,∀x,span P u v x:=by
  let _:=u.toRingHom.toAlgebra
  have :Module.Finite S P.Ring:=h
  obtain ⟨l,v,hv⟩:=Module.Finite.exists_fin (R:=S) (M:=P.Ring)
  refine ⟨l,v,fun x=>?_⟩
  obtain ⟨c,hc⟩:= (Submodule.mem_span_range_iff_exists_fun S).mp (hv.ge (Submodule.mem_top (x:=x)))
  exact ⟨c,hc⟩

theorem check (h₁:span P u w 1)(h₂:∀i j,span P u w (gen P i*w j))
    (a:S)(h₃:∀i,∃b:S,u b=u a*w i):u.toRingHom.Finite ∧ Conducts P u a:=by
  let _:=u.toRingHom.toAlgebra
  let V:=Submodule.span S (range w)
  have h (x:P.Ring):x∈V ↔ span P u w x:=Submodule.mem_span_range_iff_exists_fun S
  let L:Subalgebra B P.Ring:=
    {carrier:={v|∀x∈V,v*x∈V}
     zero_mem':=by intro x _;rw [zero_mul];exact V.zero_mem
     one_mem':=by intro x hx;rw [one_mul];exact hx
     add_mem' t e:=by intro x hx;rw [add_mul];exact V.add_mem (t x hx) (e x hx)
     mul_mem' t e:=by intro x hx;rw [mul_assoc];exact t _ (e x hx)
     algebraMap_mem' y:=by intro x hx;rw [←u.commutes];exact V.smul_mem (algebraMap B S y) hx}
  have e (i):gen P i∈L:=by
    intro x hx
    obtain ⟨c,rfl⟩:=(h x).mp hx
    rw [Finset.mul_sum]
    refine V.sum_mem fun j _=>?_
    rw [mul_left_comm]
    exact V.smul_mem (c j) ((h _).mpr (h₂ i j))
  have full:=BoundaryParameter.generated P L (e none) (fun i=>e (some i))
  have top:V=⊤:=by
    refine top_unique fun x _=>?_
    have hm:x∈L:=full.ge (show x∈⊤ from trivial)
    simpa only [mul_one] using hm 1 ((h _).mpr h₁)
  refine ⟨(show Module.Finite S P.Ring from Module.Finite.of_fg_top (top ▸ Submodule.fg_span (finite_range w))),?_⟩
  choose v hv using h₃
  intro x
  obtain ⟨c,rfl⟩:=(h x).mp (top.ge Submodule.mem_top)
  refine ⟨∑i,c i*v i,?_⟩
  rw [map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [map_mul,hv,mul_left_comm]

end Finite

end d43span

/-!
## Spreading all multiplication matrices and denominators
-/

section d43matrix

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
variable (u:T A R E→ₐ[E]P.Ring)
open BoundaryAffine (k)
namespace Arrow
variable {M u}(H:Arrow M u)
local notation "F" => large (Line.source ∘ (L:Arrow M u→_))
local notation "b" => H.L.source
local notation "Q" => H.L.poles
local notation "ψ" => H.L.φ
open SharpPeriods.BoundarySpreading.Finite (span gen Conducts)

theorem generator (i): ψ (gen Q i)=gen P i:=by
  cases i
  · exact H.L.on_t
  exact H.L.on_u _

variable {l:ℕ}(w:Fin l→P.Ring)
theorem coefficients (x:P.Ring)(h:span P u w x): ∀ᶠG in F, ∀(a:Fin l→G.L.poles.Ring)(z:G.L.poles.Ring),
    (∀i,G.L.φ (a i)=w i) → G.L.φ z=x → span G.L.poles G.v a z:=by
  obtain ⟨c,hc⟩:=h
  have e:∀ᶠG in F,∀i,c i∈range G.embed:=Filter.eventually_all.mpr fun i=>tensor _ (c i)
  filter_upwards [e] with G hG a z ha hz
  choose v hv using hG
  refine ⟨v,G.L.inj ?_⟩
  rw [map_sum,hz,←hc]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [map_mul,G.eqn,ha]
  exact congrArg (fun t=>u t*w i) (hv i)

variable (c:T A R E)
theorem integral (h:u.toRingHom.Finite)(he:Conducts P u c):
    ∀ᶠG in F,∀a,G.embed a=c → G.v.toRingHom.Finite ∧ Conducts G.L.poles G.v a:=by
  obtain ⟨t,v,hv⟩:=Finite.basis P u h
  choose z hz using fun i=>he (v i)
  have a:∀ᶠG in F,∀i,v i∈range G.L.φ:=Filter.eventually_all.mpr fun i=>Line.lift _ (v i)
  have b':∀ᶠG in F,∀i,z i∈range G.embed:=Filter.eventually_all.mpr fun i=>tensor _ (z i)
  have d:=coefficients (M:=M) v 1 (hv 1)
  have e:=Filter.eventually_all.mpr fun i:Option (Fin n)=>Filter.eventually_all.mpr fun j:Fin t=>
    coefficients (M:=M) v _ (hv (gen P i*v j))
  filter_upwards [a,b',d,e] with G hG gG hd he' a' ha'
  choose w hw using hG
  apply Finite.check G.L.poles G.v w (hd w 1 hw (map_one _))
  · exact fun i j=>he' i j w _ hw (by rw [map_mul,G.generator,hw])
  intro i
  obtain ⟨p,hp⟩:=gG i
  refine ⟨p,G.L.inj ?_⟩
  rw [map_mul,G.eqn,G.eqn,hw]
  exact (congrArg u hp).trans ((hz i).trans (congrArg (fun y=>u y*v i) ha'.symm))

end Arrow

end d43matrix

end
end SharpPeriods.BoundarySpreading
