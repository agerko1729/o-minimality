module

public import PeriodDeligneModification

@[expose] public section

/-! # The lifting property of finite birational homomorphisms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]

structure Normalizes (f : R →ₐ[ℂ] S) : Prop where
  inj : Injective f
  finite : f.toRingHom.Finite
  frac : ∀v:S,∃a b:R,a≠0 ∧ f a*v=f b

variable [IsDomain R] [IsDomain S] [IsDomain T] (f : R →ₐ[ℂ] S)

abbrev K (R : Type) [CommRing R] := FractionRing R
abbrev incl (R : Type) [CommRing R] := algebraMap R (K R)
theorem faithful (R : Type) [CommRing R] : Injective (incl R) := IsFractionRing.injective _ _

def extend (h : Injective f) : K R →+* K S :=
  IsFractionRing.lift (g:=(incl S).comp f.toRingHom) ((faithful S).comp h)

theorem ext (h : Injective f) (r : R) : extend f h (incl R r)=incl S (f r) :=
  IsFractionRing.lift_algebraMap _ _

theorem surj (h : Normalizes f) : Surjective (extend f h.inj) := by
  let F := extend f h.inj
  have e (x : S) : ∃a,F a=incl S x := by
    obtain ⟨a,b,ha,he⟩ := h.frac x
    use incl R b / incl R a
    rw [map_div₀,show F _ = _ from ext f h.inj b,show F _ = _ from ext f h.inj a]
    have hn : incl S (f a)≠0 := by
      rw [← map_zero (incl S),← map_zero f];exact ((faithful S).comp h.inj).ne ha
    rw [div_eq_iff hn,← map_mul,mul_comm,he]
  intro x
  obtain ⟨a,b,_,e'⟩ := IsFractionRing.div_surjective S x
  obtain ⟨u,hu⟩ := e a
  obtain ⟨v,hv⟩ := e b
  exact ⟨u/v,by change F _=_;rw [map_div₀,hu,hv];exact e'⟩

variable (h : Normalizes f) (g : R →ₐ[ℂ] T) (hg : Injective g)
include h hg in
theorem field : ∃u:S →+* K T,(incl T).comp g.toRingHom=u.comp f.toRingHom := by
  let e := RingEquiv.ofBijective (extend f h.inj) ⟨RingHom.injective _,surj f h⟩
  use (extend g hg).comp (e.symm.toRingHom.comp (incl S))
  ext r;change incl T (g r)=extend g hg (e.symm (incl S (f r)))
  rw [← show e (incl R r)=_ from ext f h.inj r,e.symm_apply_apply,ext]

end SharpPeriods.DeligneNormalization


end

/-! ## Extension through the normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]

variable (f : R →ₐ[ℂ] S) (h : Normalizes f) (g : R →ₐ[ℂ] T) (hg : Injective g)
include h hg

theorem unique [IsDomain T] (u v : S →ₐ[ℂ] T) (hu : u.comp f=g) (hv : v.comp f=g) : u=v := by
  apply AlgHom.ext;intro s
  obtain ⟨a,b,ha,e⟩ := h.frac s
  have hn : g a≠0 := by rw [← map_zero g];exact hg.ne ha
  apply mul_left_cancel₀ hn
  calc
    g a*u s = u (f a*s) := by rw [← hu,map_mul];rfl
    _ = v (f a*s) := by rw [e];exact DFunLike.congr_fun (hu.trans hv.symm) _
    _ = g a*v s := by rw [← hv,map_mul];rfl

theorem lifting [IsDomain S] [IsDomain T] [IsIntegrallyClosed T] :
    ∃!u:S →ₐ[ℂ] T,u.comp f=g := by
  let _ := Function.Injective.isDomain f h.inj
  obtain ⟨u,he⟩ := field f h g hg
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite R S := h.finite
  have e (x : S) : ∃y,incl T y=u x := IsIntegrallyClosed.isIntegral_iff.mp
    ((IsIntegral.of_finite R x).map_of_comp_eq g.toRingHom u he)
  choose v hv using e
  have t (x : R) : v (f x)=g x :=
    faithful T ((hv _).trans (DFunLike.congr_fun he x).symm)
  let w : S →ₐ[ℂ] T :=
    { toFun := v
      map_add' := fun x y => faithful T (by rw [map_add,hv,hv,hv,map_add])
      map_mul' := fun x y => faithful T (by rw [map_mul,hv,hv,hv,map_mul])
      map_zero' := by rw [← map_zero f,t,map_zero]
      map_one' := by rw [← map_one f,t,map_one]
      commutes' := fun z => by rw [← f.commutes z,t,g.commutes] }
  have ew : w.comp f=g := AlgHom.ext t
  exact ⟨w,ew,fun v ev => unique f h g hg v w ev ew⟩

end SharpPeriods.DeligneNormalization


end

/-! ## The integral closure in the common fraction field -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]

variable (f : R →ₐ[ℂ] S) (h : Normalizes f)
include h

theorem finiteType [Algebra.FiniteType ℂ S] : Algebra.FiniteType ℂ R := by
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite R S := h.finite
  have : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  exact ⟨fg_of_fg_of_fg ℂ R S Algebra.FiniteType.out Module.Finite.fg_top h.inj⟩

theorem closure [IsDomain S] [IsIntegrallyClosed S] :
    let _ := ((incl S).comp f.toRingHom).toAlgebra
    IsFractionRing R (K S) ∧ IsIntegralClosure S R (K S) := by
  let _ := Function.Injective.isDomain f h.inj
  let _ := f.toRingHom.toAlgebra
  let _ := ((incl S).comp f.toRingHom).toAlgebra
  let _ : SMul S (K S) := (inferInstance : Algebra S (K S)).toSMul
  let _ : SMul R (K S) := (inferInstance : Algebra R (K S)).toSMul
  have : IsScalarTower R S (K S) := IsScalarTower.of_algebraMap_eq (R:=R) (S:=S) (A:=K S) fun _ => rfl
  have : Module.Finite R S := h.finite
  have : FaithfulSMul R (K S) := (faithfulSMul_iff_algebraMap_injective R (K S)).mpr ((faithful S).comp h.inj)
  constructor
  · apply IsFractionRing.of_field
    intro x
    obtain ⟨y,rfl⟩ := surj f h x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R y
    exact ⟨a,b,by rw [map_div₀,ext,ext];rfl⟩
  refine ⟨faithful S,fun {x} => ?_⟩
  constructor
  · exact fun e => IsIntegrallyClosed.isIntegral_iff.mp e.tower_top
  rintro ⟨v,rfl⟩;exact (IsIntegral.of_finite R v).algebraMap

theorem invertible [IsDomain S] [IsIntegrallyClosed R] : Surjective f := by
  let _ := Function.Injective.isDomain f h.inj
  obtain ⟨u,e,_⟩ := lifting f h (AlgHom.id ℂ R) injective_id
  have t : (f.comp u).comp f=f := by rw [AlgHom.comp_assoc,e,AlgHom.comp_id]
  have g := unique f h f h.inj (f.comp u) (AlgHom.id ℂ S) t (AlgHom.id_comp f)
  exact fun y => ⟨u y,DFunLike.congr_fun g y⟩

end SharpPeriods.DeligneNormalization


end

/-! ## The conductor and extension of points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]

variable (f : R →ₐ[ℂ] S)

def conductor : Ideal R where
  carrier := {x | ∀s:S, f x*s ∈ f.range}
  zero_mem' := fun _ => by rw [map_zero,zero_mul];exact f.range.zero_mem
  add_mem' a b := fun x => by rw [map_add,add_mul];exact f.range.add_mem (a x) (b x)
  smul_mem' r _ a := fun x => by
    rw [smul_eq_mul,map_mul,mul_assoc]
    exact f.range.mul_mem ⟨r,rfl⟩ (a x)

theorem point (h : Injective f) (g : R →ₐ[ℂ] ℂ) (r : R) (hr : r∈conductor f) (gr : g r≠0) :
    ∃!u:S →ₐ[ℂ] ℂ,u.comp f=g := by
  have e (x : S) : ∃y, f y=f r*x := hr x
  choose v hv using e
  let w (x : S) := g (v x)/g r
  have t (x : R) : w (f x)=g x := by
    dsimp only [w]
    rw [show v (f x)=r*x from h (by rw [hv,map_mul]),map_mul,mul_div_cancel_left₀ _ gr]
  let u : S →ₐ[ℂ] ℂ :=
    { toFun := w
      map_add' := fun x y => by
        have a : v (x+y)=v x+v y := h (by rw [map_add,hv,hv,hv,mul_add])
        dsimp only [w];rw [a,map_add,add_div]
      map_mul' := fun x y => by
        have a : v (x*y)*r=v x*v y := h (by rw [map_mul,map_mul,hv,hv,hv];ring)
        dsimp only [w];field_simp
        rw [← map_mul,← map_mul,a]
      map_zero' := by rw [← map_zero f,t,map_zero]
      map_one' := by rw [← map_one f,t,map_one]
      commutes' := fun z => by rw [← f.commutes z,t,g.commutes] }
  refine ⟨u,AlgHom.ext t,fun z ez => AlgHom.ext fun x => ?_⟩
  change z x=g (v x)/g r
  rw [eq_div_iff gr,← ez,AlgHom.comp_apply,AlgHom.comp_apply,hv,map_mul,mul_comm]

end SharpPeriods.DeligneNormalization


end

/-! ## A single denominator clears the whole normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalization
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]

variable [IsDomain S] (f : R →ₐ[ℂ] S) (h : Normalizes f)

include h in
theorem nonzero : ∃r∈conductor f,r≠0 := by
  let _ := Function.Injective.isDomain f h.inj
  let _ := f.toRingHom.toAlgebra
  have : Module.Finite R S := h.finite
  obtain ⟨t,ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule R S).FG)
  choose a b ha e using h.frac
  let v := ∏x∈t,a x
  have hv : v≠0 := Finset.prod_ne_zero_iff.mpr (fun x _ => ha x)
  refine ⟨v,fun x => ?_,hv⟩
  have hx : x∈Submodule.span R (t:Set S) := by rw [ht];trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem a hx
    refine ⟨d*b x,?_⟩
    change f (d*b x)=f (∏i∈t,a i)*x
    rw [hd,map_mul,map_mul,← e];ring
  | zero => rw [mul_zero];exact f.range.zero_mem
  | add x y _ _ p q => rw [mul_add];exact f.range.add_mem p q
  | smul r x _ ih =>
    rw [Algebra.smul_def,mul_left_comm]
    exact f.range.mul_mem ⟨r,rfl⟩ ih

end SharpPeriods.DeligneNormalization
