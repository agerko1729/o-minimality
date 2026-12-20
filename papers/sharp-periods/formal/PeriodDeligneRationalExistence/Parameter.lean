module

public import PeriodDeligneRationalCurves
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

@[expose] public section

/-! # A rational function field and its polynomial coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalExistence
open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev K := RatFunc ℂ
abbrev t : K := RatFunc.X
abbrev c : ℂ →+* K := algebraMap ℂ K
abbrev poly : Polynomial ℂ →ₐ[ℂ] K := Algebra.algHom ℂ _ _
theorem faithful : Injective poly := IsFractionRing.injective (Polynomial ℂ) K
theorem at_X : poly X=t := RatFunc.algebraMap_X
theorem at_C (v : ℂ) : poly (C v)=c v := poly.commutes v
theorem at_poly : aeval t=poly := Polynomial.algHom_ext (by rw [aeval_X,at_X])

theorem varying (v : ℂ) : t≠c v := by
  rw [← at_X,← at_C,ne_eq,faithful.eq_iff]
  exact sub_ne_zero.mp (X_sub_C_ne_zero v)

structure Generates (f : R →ₐ[ℂ] K) : Prop where
  inj : Injective f
  frac : ∀x:K,∃a b:R,a≠0 ∧ f a*x=f b

variable (f : R →ₐ[ℂ] K) (h : Generates f)
include h in
theorem nonconstant : ∃r:R,∀z:ℂ,f r≠c z := by
  by_contra! e
  obtain ⟨a,b,ha,r⟩ := h.frac t
  have hn : f a≠0 := by rw [← map_zero f]; exact h.inj.ne ha
  obtain ⟨z,hz⟩ := e a
  obtain ⟨v,hv⟩ := e b
  apply varying (v/z)
  rw [map_div₀,← hz,← hv,eq_div_iff hn,mul_comm,r]

def Integral (x:K) := ∃p:Polynomial R,p.Monic ∧ p.eval₂ f.toRingHom x=0

theorem normalize (x:K) (p : Polynomial R) (u : IsUnit p.leadingCoeff)
    (r : p.eval₂ f.toRingHom x=0) : Integral f x := by
  use u.unit⁻¹ • p,monic_of_isUnit_leadingCoeff_inv_smul u
  rw [Units.smul_def,smul_eq_C_mul,eval₂_mul,r,mul_zero]

end SharpPeriods.DeligneRationalExistence


end

/-! ## An integral coordinate at a pole of any nonconstant element -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalExistence
open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev η := algebraMap ℂ R
variable (f : R →ₐ[ℂ] K) (r : R)

def eqn := (f r).num.map η - C r * (f r).denom.map η

theorem eval_t : (eqn f r).eval₂ f.toRingHom t=0 := by
  have e (v : Polynomial ℂ) : (v.map η).eval₂ f.toRingHom t=poly v := by
    rw [eval₂_map,show f.toRingHom.comp η=c from RingHom.ext f.commutes,← aeval_def,at_poly]
  rw [eqn,eval₂_sub,eval₂_mul,eval₂_C,e,e,sub_eq_zero]
  apply (div_eq_iff ?_).mp (RatFunc.num_div_denom _)
  change poly _≠0;rw [← map_zero poly];exact faithful.ne (RatFunc.denom_ne_zero _)

theorem eval_a (z : ℂ) :
    (eqn f r).eval (η z)=η ((f r).num.eval z)-r*η ((f r).denom.eval z) := by
  rw [eqn,eval_sub,eval_mul,eval_C,eval_map_apply,eval_map_apply]

theorem roots_disjoint (x : K) (z : ℂ) (p : x.denom.eval z=0) : x.num.eval z≠0 := by
  obtain ⟨a,b,e⟩ := RatFunc.isCoprime_num_denom x
  intro q
  have t := congrArg (Polynomial.eval z) e
  simp [p,q] at t

variable [IsDomain R]
theorem at_root (z : ℂ) (e : (f r).denom.eval z=0) : Integral f (t-c z)⁻¹ := by
  let p := (eqn f r).comp (X+C (η z))
  have q : IsUnit (p.coeff 0) := by
    rw [coeff_zero_eq_eval_zero,show p=(eqn f r).comp _ from rfl,eval_comp,eval_add,eval_X,
      eval_C,zero_add,eval_a,e,map_zero,mul_zero,sub_zero]
    exact (isUnit_iff_ne_zero.mpr (roots_disjoint _ _ e)).map η
  apply normalize f _ p.reverse
  · rwa [reverse_leadingCoeff,trailingCoeff,natTrailingDegree_eq_zero.mpr (Or.inr q.ne_zero)]
  let _ := invertibleOfNonzero (sub_ne_zero.mpr (varying z))
  rw [← invOf_eq_inv,eval₂_reverse_eq_zero_iff,show p=(eqn f r).comp _ from rfl,
    eval₂_comp,eval₂_add,eval₂_X,eval₂_C,show f.toRingHom (η z)=c z from f.commutes _,sub_add_cancel]
  exact eval_t f r

theorem infinity (d : (f r).denom.degree=0) (h : ∀z,f r≠c z) : Integral f t := by
  have a := eq_C_of_degree_le_zero d.le
  have n : 0<(f r).num.degree := by
    by_contra! t
    have b := eq_C_of_degree_le_zero t
    apply h ((f r).num.coeff 0/(f r).denom.coeff 0)
    have e : poly (f r).num/poly (f r).denom = f r := RatFunc.num_div_denom _
    rw [a,b,at_C,at_C,← map_div₀] at e
    exact e.symm
  apply normalize f t (eqn f r) _ (eval_t f r)
  have hn : 0<((f r).num.map (algebraMap ℂ R)).degree := by
    rw [degree_map_eq_of_injective (algebraMap ℂ R).injective];exact n
  have hd : (C r*(f r).denom.map η).degree ≤ 0 := by
    rw [a,map_C,← C_mul]
    exact degree_C_le
  rw [eqn,leadingCoeff_sub_of_degree_lt (hd.trans_lt hn),
    leadingCoeff_map_of_injective (algebraMap ℂ R).injective]
  exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (fun b => by rw [b,degree_zero] at n;exact not_lt_bot n))).map η

end SharpPeriods.DeligneRationalExistence


end

/-! ## Changing the parameter to put a pole at infinity -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalExistence
open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem translation (z : ℂ) : ∃e:K ≃ₐ[ℂ] K,e t=(t-c z)⁻¹ := by
  let u := (t-c z)⁻¹
  have hu : Transcendental ℂ u := by
    intro hz
    obtain ⟨r,hr⟩ := minpoly.degree_eq_one_iff.mp
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hz.isIntegral))
    apply varying (r⁻¹+z)
    rw [map_add,map_inv₀,hr,show u⁻¹=t-c z from inv_inv _,sub_add_cancel]
  let a := (transcendental_iff_injective.mp hu)
  let e : K →ₐ[ℂ] K := IsFractionRing.liftAlgHom a
  have h : e t=u := by
    rw [← at_X]
    exact (IsFractionRing.lift_algebraMap (K:=K) a X).trans (aeval_X u)
  have b : e (t⁻¹+c z)=t := by rw [map_add,map_inv₀,h,e.commutes,show u⁻¹=t-c z from inv_inv _,sub_add_cancel]
  have d (p:Polynomial ℂ) : e (aeval (t⁻¹+c z) p)=poly p := by
    rw [← aeval_algHom_apply,b,at_poly]
  have s : Surjective e := fun x => ⟨aeval (t⁻¹+c z) x.num / aeval (t⁻¹+c z) x.denom,by
    rw [map_div₀,d,d];exact RatFunc.num_div_denom _⟩
  exact ⟨AlgEquiv.ofBijective e ⟨e.injective,s⟩,h⟩

theorem prepare (f : R →ₐ[ℂ] K) (h : Generates f) :
    ∃g:R →ₐ[ℂ] K,Generates g ∧ Integral g t := by
  have _ := Function.Injective.isDomain f h.inj
  obtain ⟨r,hr⟩ := nonconstant f h
  by_cases a : (f r).denom.degree=0
  · exact ⟨f,h,infinity f r a hr⟩
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (f r).denom a
  obtain ⟨e,he⟩ := translation z
  let g := e.symm.toAlgHom.comp f
  have b (v) : e (g v)=f v := e.apply_symm_apply _
  refine ⟨g,⟨e.symm.injective.comp h.inj,fun x => ?_⟩,?_⟩
  · obtain ⟨a,y,ha,hy⟩ := h.frac (e x)
    exact ⟨a,y,ha,e.injective (by rw [map_mul,b,b,hy])⟩
  obtain ⟨p,hp,w⟩ := at_root f r z hz
  refine ⟨p,hp,e.injective ?_⟩
  change e.toRingEquiv.toRingHom (p.eval₂ g.toRingHom t) = _
  rw [map_zero,hom_eval₂,show e.toRingEquiv.toRingHom.comp g.toRingHom=f.toRingHom from RingHom.ext b]
  exact (congrArg (fun y => p.eval₂ f.toRingHom y) he).trans w

end SharpPeriods.DeligneRationalExistence


end

/-! ## Localizing the affine line at all denominator roots -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalExistence
open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]
open DeligneKummer
variable {n : ℕ} (P : Poles ℂ n)

theorem valid : IsUnit (poly P.den) :=
  isUnit_iff_ne_zero.mpr (by rw [← map_zero poly];exact faithful.ne P.monic.ne_zero)

def embed : P.Ring →ₐ[ℂ] K := IsLocalization.Away.liftAlgHom P.den (valid P)
theorem embed_lift (q : Polynomial ℂ) : embed P (P.lift q)=poly q :=
  IsLocalization.Away.lift_eq (g:=poly.toRingHom) _ (valid P) _

theorem injects : Injective (embed P) := by
  apply (injective_iff_map_eq_zero' _).mpr
  intro x;refine ⟨fun hx => ?_,fun e => by rw [e,map_zero]⟩
  obtain ⟨m,p,hp⟩ := IsLocalization.Away.surj P.den x
  have hz : p=0 := faithful (by rw [← embed_lift P,← hp,map_mul,hx,zero_mul,map_zero])
  apply ((IsLocalization.Away.algebraMap_isUnit (S:=P.Ring) P.den).pow m).mul_right_cancel
  rw [hp,hz,map_zero,zero_mul]

theorem units (q : Polynomial ℂ) (h : q.Monic) (hz : ∀z∈q.roots,z∈range P.a) :
    IsUnit (P.lift q) := by
  have e (s : Multiset ℂ) (g : ∀z∈s,z∈range P.a) :
      IsUnit (P.lift (s.map (fun z => X-C z)).prod) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul]
      refine IsUnit.mul ?_ (ih fun a ha => g _ (Multiset.mem_cons_of_mem ha))
      obtain ⟨i,rfl⟩ := g z (Multiset.mem_cons_self ..)
      rw [← Poles.factor,P.value];exact P.unit _
  rw [(IsAlgClosed.splits q).eq_prod_roots_of_monic h]
  exact e q.roots hz

theorem belongs (x : K) (g : ∀z∈x.denom.roots,z∈range P.a) : x∈(embed P).range := by
  have u := units P _ x.monic_denom g
  let v := P.lift x.num * (u.unit⁻¹ : P.Ringˣ).val
  refine ⟨v,?_⟩
  have e : v*P.lift x.denom=P.lift x.num := by
    unfold v
    rw [mul_assoc,show (u.unit⁻¹ : P.Ringˣ).val * P.lift x.denom=1 from u.unit.inv_mul,mul_one]
  have p : poly x.denom≠0 := by rw [← map_zero poly];exact faithful.ne x.denom_ne_zero
  change embed P v=x
  apply mul_right_cancel₀ p
  rw [← embed_lift P,← map_mul,e,embed_lift,embed_lift]
  exact (div_eq_iff p).mp (RatFunc.num_div_denom x)

end SharpPeriods.DeligneRationalExistence


end

/-! ## An intrinsic finite list of punctures from a generating set -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRationalExistence
open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]
open DeligneKummer
variable {n : ℕ} (P : Poles ℂ n)

variable (f : R →ₐ[ℂ] K)
def occurs : Prop := ∀i,∃r:R,P.a i∈(f r).denom.roots

theorem poles [Algebra.FiniteType ℂ R] :
    ∃ (n : ℕ) (P : Poles ℂ n) (a : R →ₐ[ℂ] P.Ring),
      (embed P).comp a=f ∧ occurs P f := by
  obtain ⟨s,hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℂ R).FG)
  let u := s.biUnion (fun x => (f x).denom.roots.toFinset)
  let l := (Fintype.equivFin u).symm
  let b := fun i => (l i).val
  have hb : Injective b := Subtype.val_injective.comp l.injective
  let P : Poles ℂ _ := ⟨b,fun _ _ e => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hb.ne e))⟩
  have cover : ⊤ ≤ (embed P).range.comap f := by
    rw [← hs]
    apply Algebra.adjoin_le
    intro r hr
    apply belongs P (f r)
    intro z hz
    have e : z∈u := Finset.mem_biUnion.mpr ⟨r,hr,Multiset.mem_toFinset.mpr hz⟩
    exact ⟨l.symm ⟨z,e⟩,congrArg Subtype.val (l.apply_symm_apply ⟨z,e⟩)⟩
  let g := f.codRestrict (embed P).range fun r => cover (show r∈⊤ from trivial)
  let e := AlgEquiv.ofInjective (embed P) (injects P)
  refine ⟨_,P,e.symm.toAlgHom.comp g,AlgHom.ext fun r => congrArg Subtype.val (e.apply_symm_apply (g r)),?_⟩
  intro i
  obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp (l i).prop
  exact ⟨v,Multiset.mem_toFinset.mp h⟩

end SharpPeriods.DeligneRationalExistence
