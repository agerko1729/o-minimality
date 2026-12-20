module

public import PeriodBoundarySpreading.Line

@[expose] public section

/-!
# Ensuring the kernel remains nil after spreading
-/

namespace SharpPeriods.BoundarySpreading

open Set Function Filter Topology DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Descending the whole algebraic homomorphism
-/

section d43arrows

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {n m:ℕ}{P:Poles E n}(M:Marks P m)
variable (u:T A R E→ₐ[E]P.Ring)
open BoundaryAffine (k)

structure Arrow where
  L:Line A M
  v:T A R L.source.B →ₐ[L.source.B] L.poles.Ring
  eqn:∀x,L.φ (v x)=u (test L.source.f x)
variable {M}
theorem construct (L:Line A M)(ht:∀x,k u x∈L.φ.range):∃H:Arrow M u,H.L=L:=by
  let B:=L.source.B
  let D:=L.poles.Ring
  let e:=AlgEquiv.ofInjective L.φ L.inj
  let g:R→ₐ[ℂ]D:=e.symm.toAlgHom.comp ((k u).codRestrict L.φ.range ht)
  have a (x:R):L.φ (g x)=k u x:=congrArg Subtype.val (e.apply_symm_apply (⟨_,ht x⟩:L.φ.range))
  have b (t:A):g (algebraMap A R t)=algebraMap A D t:=by
    apply L.inj
    rw [a,IsScalarTower.algebraMap_apply A B D t,L.on_c,L.source.f.commutes]
    change u (Algebra.TensorProduct.includeRight (algebraMap A R t))=_
    rw [AlgHom.commutes,IsScalarTower.algebraMap_apply A E (T A R E),u.commutes]
  let d:R→ₐ[A]D:=⟨g.toRingHom,b⟩
  let v:T A R B→ₐ[B]D:=Algebra.TensorProduct.lift (Algebra.ofId B D) d (fun _ _=>Commute.all ..)
  refine ⟨⟨L,v,fun x=>?_⟩,rfl⟩
  induction x using TensorProduct.inductionOn with
  | add x y hx hy=>rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul t r=>
    have eq:L.source.f t ⊗ₜ[A] r=L.source.f t • right A R E r:=by
      change _=L.source.f t • (1:E) ⊗ₜ[A] r
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    change L.φ (L.poles.c t * g r)=u (L.source.f t ⊗ₜ[A] r)
    rw [map_mul,L.on_c,a,eq,map_smul,Algebra.smul_def]
    rfl

variable (M)
theorem arrows [Algebra.FiniteType ℂ R]:
    ∀ᶠz:Line A M in large Line.source,∃h:Arrow M u,h.L=z:=by
  obtain ⟨s,hs⟩:=Algebra.FiniteType.out (R:=ℂ) (A:=R)
  have a:∀ᶠz:Line A M in large Line.source,∀x∈s,k u x∈z.φ.range:=
    s.eventually_all.mpr fun x _=>Line.lift (id:Line A M→_) (k u x)
  filter_upwards [a] with L h
  apply construct
  have e:Algebra.adjoin ℂ (s:Set R)≤L.φ.range.comap (k u):=Algebra.adjoin_le h
  rw [hs] at e
  exact fun x=>e (show x∈⊤ from trivial)

end d43arrows

/-!
## Ensuring the kernel remains nil after spreading
-/

section d43kernel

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

abbrev embed:=test (R:=R) (b).f
theorem k_eq (x:R):H.L.φ (k H.v x)=k u x:=by
  change H.L.φ (H.v (1 ⊗ₜ[A] x))=u (1 ⊗ₜ[A] x)
  rw [H.eqn,Algebra.TensorProduct.map_tmul,map_one];rfl

variable [IsDomain A][IsNoetherianRing R]
omit [Algebra ℂ R][IsScalarTower ℂ A R] in
theorem nil (hj:Injective (algebraMap A E))(hu:RingHom.ker u≤(⊥:Ideal (T A R E)).radical):
    ∀ᶠH in F,Module.Flat A H.L.source.B → RingHom.ker H.v≤(⊥:Ideal (T A R H.L.source.B)).radical:=by
  obtain ⟨c,hc,e⟩:=clear A R
  filter_upwards [unit (Line.source ∘ (L:Arrow M u→_)) _ ((map_ne_zero_iff _ hj).mpr hc)] with Z hz hs
  let _:=hs
  have hg:Injective Z.embed:=injects _ Z.L.source.inj e (hz _ (Z.L.source.f.commutes c))
  intro v hv
  have h:u (Z.embed v)=0:=(Z.eqn v).symm.trans (by rw [show Z.v v=0 from hv,map_zero])
  obtain ⟨j,hj⟩:=hu h
  exact ⟨j,hg (show Z.embed (v^j)=Z.embed 0 by rw [map_zero,map_pow];exact hj)⟩
end Arrow

end d43kernel

end
end SharpPeriods.BoundarySpreading
