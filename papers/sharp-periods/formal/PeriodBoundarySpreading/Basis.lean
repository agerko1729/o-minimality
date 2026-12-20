module

public import PeriodBoundaryParameter.Theorem

@[expose] public section

/-!
# Selecting finitely many coefficients in an extension field
-/

namespace SharpPeriods.BoundarySpreading

open Set Function Filter Topology DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## A single localization makes all flat field tests faithful
-/

section d43faith

open scoped Classical TensorProduct
open BoundaryAffine (T)
variable (A R:Type)[CommRing A][CommRing R][IsDomain A][Algebra A R]

abbrev K:=FractionRing A
abbrev φ:=TensorProduct.mk A (K A) R 1
def Removes (c:A):=∀v:R,φ A R v=0 → c • v=0
theorem clear [IsNoetherianRing R]:∃c:A,c≠0 ∧ Removes A R c:=by
  let L:R→ₐ[A] T A R (K A):=Algebra.TensorProduct.includeRight
  obtain ⟨s,hs⟩:=(RingHom.ker L).fg_of_isNoetherianRing
  have e (v:R):∃a:A,a≠0 ∧ (v∈s → a • v=0):=by
    by_cases h:v∈s
    · have he:φ A R v=0:=show v∈RingHom.ker L from hs ▸ Ideal.subset_span h
      obtain ⟨u,hu⟩:=(IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) (φ A R)).mp he
      exact ⟨u,mem_nonZeroDivisors_iff_ne_zero.mp u.prop,fun _=>hu⟩
    exact ⟨1,one_ne_zero,fun a=>(h a).elim⟩
  choose a ha t using e
  let c:=∏u∈s,a u
  refine ⟨c,Finset.prod_ne_zero_iff.mpr fun i _=>ha i,fun v hv=>?_⟩
  have z:v∈Ideal.span (s:Set R):=hs.symm ▸ (show v∈RingHom.ker L from hv)
  clear hv
  induction z using Submodule.span_induction with
  | mem v h=>
    obtain ⟨z,e'⟩:=Finset.dvd_prod_of_mem a h
    rw [show c=a v*z from e',mul_comm,mul_smul,t v h,smul_zero]
  | zero=>exact smul_zero _
  | add v w _ _ u z=>rw [smul_add,u,z,add_zero]
  | smul r v _ h=>rw [smul_comm,h,smul_zero]

variable {A R}{B E:Type}[CommRing B][CommRing E][Algebra A B][Algebra A E]
abbrev test (j:B→ₐ[A]E):T A R B→ₐ[A]T A R E:=Algebra.TensorProduct.map j (.id A R)

theorem injects [Module.Flat A B](j:B→ₐ[A]E)(hj:Injective j){c:A}
    (hc:Removes A R c)(hu:IsUnit (algebraMap A B c)):Injective (test (R:=R) j):=by
  let r:=φ A R
  have killed (x:B⊗[A]r.ker): x=0:=by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb=>rw [ha,hb,add_zero]
    | tmul b v=>
      have e:c • v=0:=Subtype.ext (hc v.val v.prop)
      obtain ⟨z,hz⟩:=hu.dvd (a:=b)
      rw [hz,←Algebra.smul_def,TensorProduct.smul_tmul,e,TensorProduct.tmul_zero]
  have p:Injective (r.lTensor B):=by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨u,rfl⟩:=((Module.Flat.lTensor_exact B r.exact_subtype_ker_map) x).mp hx
    rw [killed u,map_zero]
  let V:=T A R (K A)
  have : Module.Flat A V:=Module.Flat.trans A (K A) V
  have q:Injective (j.toLinearMap.rTensor V):=Module.Flat.rTensor_preserves_injective_linearMap _ hj
  have e (x:T A R B):j.toLinearMap.rTensor V (r.lTensor B x)=r.lTensor E (test j x):=by
    induction x using TensorProduct.inductionOn with
    | tmul b v=>rfl
    | add a b ha hb=>rw [map_add,map_add,map_add,map_add,ha,hb]
  exact fun _ _ h=>p (q ((e _).trans ((congrArg (r.lTensor E) h).trans (e _).symm)))

end d43faith

/-!
## Selecting finitely many coefficients in an extension field
-/

section d43filter

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra A E][Algebra A R]

variable (A E) in
structure Base where
  B : Type
  [ring:CommRing B]
  [complex:Algebra ℂ B]
  [base:Algebra A B]
  [tower:IsScalarTower ℂ A B]
  f : B→ₐ[A]E
  inj : Injective f
attribute [instance] Base.ring Base.complex Base.base Base.tower
abbrev Base.j [Algebra ℂ E][IsScalarTower ℂ A E](U:Base A E):U.B→ₐ[ℂ]E:=U.f.restrictScalars ℂ

variable {Z:Type*}(v:Z→Base A E)
def large:Filter Z where
  sets:={s|∃a:Finset E,∀z,(↑a:Set E)⊆range (v z).f → z∈s}
  univ_sets:=⟨∅,fun _ _=>trivial⟩
  sets_of_superset h e:=by obtain ⟨s,hs⟩:=h;exact ⟨s,fun z hz=>e (hs z hz)⟩
  inter_sets a b:=by
    obtain ⟨s,hs⟩:=a
    obtain ⟨t,ht⟩:=b
    exact ⟨s∪t,fun z hz=>⟨hs z (fun _ h=>hz (Finset.mem_union_left _ h)),ht z (fun _ h=>hz (Finset.mem_union_right _ h))⟩⟩

theorem exists_range (x:E):∀ᶠz in large v,x∈range (v z).f:=⟨{x},fun _ h=>h (Finset.mem_singleton_self x)⟩

theorem unit (x:E)(h:x≠0):∀ᶠz in large v,∀a:(v z).B,(v z).f a=x → IsUnit a:=by
  filter_upwards [exists_range v x⁻¹] with z hz a ha
  obtain ⟨b,hb⟩:=hz
  exact isUnit_iff_exists_inv.mpr ⟨b,(v z).inj (by rw [map_mul,ha,hb,map_one,mul_inv_cancel₀ h])⟩

theorem push {W:Type*}(p:W→Z)(t:W→Prop)(h:∀ᶠw in large (v ∘ p),t w):
    ∀ᶠz in large v,∀w,p w=z → t w:=by
  obtain ⟨s,hs⟩:=h
  exact ⟨s,fun z hz w he=>hs w (by change (↑s:Set E)⊆range (v (p w)).f;rw [he];exact hz)⟩

theorem tensor (x:T A R E): ∀ᶠz in large v,x∈range (test (R:=R) (v z).f):=by
  induction x using TensorProduct.inductionOn with
  | tmul a r=>
    filter_upwards [exists_range v a] with z hz
    obtain ⟨b,rfl⟩:=hz
    exact ⟨b ⊗ₜ[A] r,rfl⟩
  | add a b ha hb=>
    filter_upwards [ha,hb] with z h e
    obtain ⟨u,rfl⟩:=h
    obtain ⟨w,rfl⟩:=e
    exact ⟨u+w,map_add ..⟩

end d43filter

end
end SharpPeriods.BoundarySpreading
