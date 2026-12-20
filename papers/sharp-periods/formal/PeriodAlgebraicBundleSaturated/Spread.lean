module

public import PeriodAlgebraicBundleSaturated.Cube

@[expose] public section

/-! # Recognizing localization by lifting fractions and annihilating torsion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open scoped TensorProduct
variable {L R S T : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
    [Algebra R L] [Algebra S L] [Algebra T L] {V W X : Type}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [Module R V] [Module S W] [Module T X]

variable [Algebra R S] [Module R W] [IsScalarTower R S W]
theorem good_iff (f : V →ₗ[R] W) : Good S R S f ↔ IsBaseChange S f := by
  constructor
  · rintro ⟨e,he⟩
    apply IsBaseChange.of_equiv (e.trans (TensorProduct.lid S W))
    intro x
    change TensorProduct.lid S W (e (unit S R _ x))=f x
    rw [he]
    exact one_smul _ _
  intro h
  refine ⟨h.equiv.trans (TensorProduct.lid S W).symm,fun x => ?_⟩
  change (TensorProduct.lid S W).symm (h.equiv (1 ⊗ₜ[R] x))=_
  rw [h.equiv_tmul,one_smul]; rfl

theorem spread (f : V →ₗ[R] W) (a : R) [IsLocalization.Away a S] : Good S R S f ↔
    (∀v,f v=0 → ∃n:ℕ,a^n • v=0) ∧ (∀w,∃(n:ℕ) (v:V),f v=algebraMap R S (a^n) • w) := by
  rw [good_iff,← isLocalizedModule_iff_isBaseChange (Submonoid.powers a)]
  constructor
  · intro h
    have := h
    constructor
    · intro x hx
      obtain ⟨⟨_,n,rfl⟩,he⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a) f).mp hx
      exact ⟨n,he⟩
    intro x
    obtain ⟨⟨y,_,n,rfl⟩,he⟩ := IsLocalizedModule.surj (Submonoid.powers a) f x
    refine ⟨n,y,?_⟩
    rw [IsScalarTower.algebraMap_smul]
    exact he.symm
  rintro ⟨hk,hl⟩
  constructor
  · intro b
    let m := Algebra.lsmul R R W (A:=S)
    exact (show m (algebraMap R S b.val) = algebraMap R (Module.End R W) b.val from m.commutes _) ▸
      (IsLocalization.map_units S b).map m
  · intro x
    obtain ⟨n,y,he⟩ := hl x
    rw [IsScalarTower.algebraMap_smul] at he
    exact ⟨⟨y,a^n,n,rfl⟩,he.symm⟩
  intro x y he
  obtain ⟨n,hn⟩ := hk (x-y) (by rw [map_sub,he,sub_self])
  rw [smul_sub,sub_eq_zero] at hn
  exact ⟨⟨_,n,rfl⟩,hn⟩

namespace Data
open AlgebraicBundleLine AlgebraicBundleCut
variable [Algebra ℂ R] [Algebra ℂ S] [IsScalarTower ℂ R S]
    (A : Data R) (B : Data S) (f : Map A.C B.C) (a : R) [IsLocalization.Away a S]
theorem away (e : A.Linear B (Open.base S) f) :
    A.Test B f S ↔ Open.Extension A.action B.action (Open.base S) f.h a := by
  let _ : Module R B.H := Module.compHom _ (algebraMap R S)
  have : IsScalarTower R S B.H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g : A.H →ₗ[R] B.H := { toFun := f.h, map_add' := map_add f.h, map_smul' := fun x y => A.lifts B (Open.base S) f e x y }
  have he := spread (S:=S) g a
  exact ⟨fun h => ⟨A.lifts B _ f e,(he.mp h).1,(he.mp h).2⟩,fun h => he.mpr ⟨h.kill,h.lift⟩⟩
end Data
end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Generic finiteness under control by exact triangles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open scoped TensorProduct
variable {L R S T : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
    [Algebra R L] [Algebra S L] [Algebra T L] {V W X : Type}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [Module R V] [Module S W] [Module T X]

def Bounded (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] :=
  ∃a:R,a≠0 ∧ ∀(b:R),a∣b → Module.Finite (Localization.Away b) (over_ (Localization.Away b) R V)

variable [Module R W] [Module R X]
theorem finite_comp [IsNoetherianRing R] [Module.Finite R V] [Module.Finite R X]
    (f : V →ₗ[R] W) (g : W →ₗ[R] X) (h : Function.Exact f g) : Module.Finite R W := by
  have : Module.Finite R g.range := inferInstance
  refine Module.Finite.of_exact (f:=f) (g:=g.rangeRestrict) ?_ (fun x => ?_)
  · intro x
    rw [← h]
    exact Subtype.ext_iff
  obtain ⟨y,hy⟩ := x.prop
  exact ⟨y,Subtype.ext hy⟩
theorem bounded_comp [IsNoetherianRing R] [IsDomain R] (f : V →ₗ[R] W) (g : W →ₗ[R] X)
    (e : Function.Exact f g) (hf : Bounded R V) (hg : Bounded R X) : Bounded R W := by
  obtain ⟨a,ha,h⟩ := hf
  obtain ⟨c,hc,i⟩ := hg
  refine ⟨a*c,mul_ne_zero ha hc,fun b hb => ?_⟩
  let L := Localization.Away b
  have := h b ((dvd_mul_right a c).trans hb)
  have := i b ((dvd_mul_left c a).trans hb)
  have := IsLocalization.flat L (Submonoid.powers b)
  exact finite_comp (f.baseChange L) (g.baseChange L) (Module.Flat.lTensor_exact L e)
theorem Bounded.transfer (f : V →ₗ[R] W) (hf : Bijective f) (h : Bounded R W) : Bounded R V := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,fun b hb => ?_⟩
  have := he b hb
  exact Module.Finite.equiv (LinearEquiv.baseChange R (Localization.Away b) _ _ (LinearEquiv.ofBijective f hf)).symm

namespace Data
open AlgebraicBundleLine AlgebraicBundleCut
variable [Algebra ℂ R] [IsNoetherianRing R] [IsDomain R] {A B C D : Data R}
abbrev FiniteAt (A : Data R) := Bounded R A.H
variable {f : Map A.C B.C} {g : Map C.C D.C} {p : Map A.C C.C} {q : Map B.C D.C}
  (hf : Compatible f) (hg : Compatible g) (hp : Compatible p) (hq : Compatible q)
omit [IsDomain R] [IsNoetherianRing R] in
include hf in
theorem finite_iso (h : Bijective f.h) (k : B.FiniteAt) : A.FiniteAt :=
  Bounded.transfer (A.map B _ f hf) h k
include hf in
theorem finite_cone (h : A.FiniteAt) (k : B.FiniteAt) : (cone f hf).FiniteAt :=
  bounded_comp (insert_ f hf) (project f hf) (loop f hf).qr k h
include hf in
theorem finite_source (h : B.FiniteAt) (k : (cone f hf).FiniteAt) : A.FiniteAt :=
  bounded_comp (project f hf) (A.map B _ f hf) (loop f hf).rp k h
include hf hg hp hq in
theorem finite_mayer (s : f.Commutes g p q) (e : Bijective s.mv.h)
    (b : B.FiniteAt) (c : C.FiniteAt) (d : D.FiniteAt) : A.FiniteAt :=
  finite_source hf b (finite_iso (paired _ _ hf hg s hp hq) (s.excision e) (finite_cone hg c d))
end Data
end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Bases on a principal open from scalar denominators -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open scoped TensorProduct
variable {L R S T : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
    [Algebra R L] [Algebra S L] [Algebra T L] {V W X : Type}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [Module R V] [Module S W] [Module T X]

theorem finite_of_spans {r : ℕ} (v : Fin r → V) (a : R) (h : ∀x:V,∃(n:ℕ) (u:Fin r→R),
    a^n • x=∑ i,u i • v i) (ha : IsUnit (algebraMap R L a)) : Module.Finite L (over_ L R V) := by
  let T := Submodule.span L (range fun i => unit L R V (v i))
  have he (x : V) : unit L R V x ∈ T := by
    obtain ⟨n,u,hu⟩ := h x
    have hd : algebraMap R L (a^n) • unit L R V x ∈ T := by
      rw [← scalar,hu]
      change (1:L) ⊗ₜ[R] (∑ i,u i • v i) ∈ T
      rw [TensorProduct.tmul_sum]
      apply T.sum_mem
      intro i _
      change unit L R V (u i • v i) ∈ T
      rw [scalar]
      exact T.smul_mem _ (Submodule.subset_span (mem_range_self i))
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp (ha.pow n)
    have hx := T.smul_mem c hd
    rwa [smul_smul,map_pow,mul_comm,hc,one_smul] at hx
  have eq : T=⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using TensorProduct.inductionOn with
    | tmul z v => simpa [unit,TensorProduct.smul_tmul'] using T.smul_mem z (he v)
    | add _ _ h i => exact T.add_mem h i
  exact Module.Finite.of_fg_top (eq ▸ Submodule.fg_span (finite_range _))

namespace Data
open AlgebraicBundleCut
variable [Algebra ℂ R] (A : Data R)
theorem supported {r : ℕ} {v : Fin r → A.C.H} {a : R}
    (ha : a≠0) (e : Open.Supports A.action v a) : A.FiniteAt :=
  ⟨a,ha,fun b hb => finite_of_spans (V:=A.H) v a e.spans (IsLocalization.Away.isUnit_of_dvd b hb)⟩

theorem finite [Algebra ℂ S] [Algebra R S] (B : Data S) (f : AlgebraicBundleLine.Map A.C B.C)
    (h : A.Test B f S) [Module.Finite S (over_ S R A.H)] : Module.Finite S B.H :=
  Module.Finite.equiv (h.choose.trans (TensorProduct.lid S B.H))
end Data
end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Generic bases of modules with finitely generated localized stalks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open scoped TensorProduct
variable {L R S T : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
    [Algebra R L] [Algebra S L] [Algebra T L] {V W X : Type}
    [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [Module R V] [Module S W] [Module T X]

variable [IsNoetherianRing R] [Module R W]
theorem Bounded.inject (f : V →ₗ[R] W) (hf : Injective f) (h : Bounded R W) : Bounded R V := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨a,ha,fun b hb => ?_⟩
  let L := Localization.Away b
  have := he b hb
  have := IsLocalization.flat L (Submonoid.powers b)
  exact Module.Finite.of_injective (f.baseChange L) (Module.Flat.lTensor_preserves_injective_linearMap f hf)
variable [Algebra ℂ R] [IsDomain R]
omit [IsNoetherianRing R] in
theorem Bounded.basis (h : Bounded R V) : ∃c:R,c≠0 ∧ SpecializationFree.BasisOn c V := by
  obtain ⟨a,ha,h⟩ := h
  let L := Localization.Away a
  have := h a dvd_rfl
  let g : V →ₗ[R] over_ L R V := TensorProduct.mk R L V 1
  have e : IsBaseChange L g := IsBaseChange.of_equiv (LinearEquiv.refl _ _) fun _ => rfl
  obtain ⟨hk,hl⟩ := (spread (S:=L) g a).mp ((good_iff g).mpr e)
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R:=L) (M:=over_ L R V)
  choose j w hw using fun i => hl (v i)
  let T := Submodule.span L (range (g ∘ w))
  have he : T=⊤ := by
    apply top_unique
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply (T.smul_mem_iff_of_isUnit (show IsUnit (algebraMap R L (a^j i)) by
      rw [map_pow];exact (IsLocalization.Away.algebraMap_isUnit a).pow _)).mp
    rw [← hw];exact Submodule.subset_span ⟨i,rfl⟩
  let U := Submodule.span R (range w)
  have hh (x : V) : ∃k:ℕ,a^k • x ∈ U := by
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp (show g x ∈ T by rw [he];trivial)
    obtain ⟨k,b,hb⟩ := AlgebraicBundleCut.Open.uniform (a:=a) c
    let y := ∑i,b i • w i
    have hy : y∈U := (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨b,rfl⟩
    have eq : g (a^k • x)=g y := by
      rw [map_smul,← IsScalarTower.algebraMap_smul L,← hc,Finset.smul_sum]
      unfold y
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have t : algebraMap R L (a^k) * c i = algebraMap R L (b i) := congrFun hb i
      rw [smul_smul,t,IsScalarTower.algebraMap_smul,map_smul];rfl
    obtain ⟨l,hg⟩ := hk (a^k • x-y) (by rw [map_sub,eq,sub_self])
    rw [smul_sub,sub_eq_zero,smul_smul,← pow_add] at hg
    exact ⟨_,hg.symm ▸ U.smul_mem _ hy⟩
  have : Module.Finite R U := Module.Finite.iff_fg.mpr (Submodule.fg_span (finite_range _))
  obtain ⟨b,r,u,hb,hu,ht⟩ := SpecializationFree.finite_basis (A:=R) (N:=U)
  refine ⟨a*b,mul_ne_zero ha hb,r,U.subtype ∘ u,hu.map' _ (LinearMap.ker_eq_bot.mpr Subtype.val_injective),
    fun x => ?_⟩
  obtain ⟨k,hk⟩ := hh x
  let z : U := ⟨a^k • x,hk⟩
  let P := Submodule.span R (range (U.subtype ∘ u))
  obtain ⟨l,hl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (ht z)
  have e : b • a^k • x ∈ P := (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨l,by
    have t := congrArg U.subtype hl
    rw [map_sum,map_smul] at t
    simpa only [map_smul,Function.comp_apply,Submodule.subtype_apply,z] using t⟩
  refine ⟨k+1,?_⟩
  rw [show (a*b)^(k+1) = (a*b^k) * (b*a^k) by rw [mul_pow,pow_succ,pow_succ];ring,mul_smul,mul_smul b]
  exact P.smul_mem _ e

end SharpPeriods.AlgebraicBundleSaturated


end

/-! ## Saturated frames for scalar actions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSaturated
open AlgebraicBundleCut
variable {R V : Type} [CommRing R] [Algebra ℂ R] [IsDomain R] [AddCommGroup V] [Module ℂ V]
    (t : Action R V)
theorem bounded_basis (h : @Bounded R V _ _ (Module.compHom V t.toRingHom)) :
    ∃(a:R) (r:ℕ) (v:Fin r→V),a≠0 ∧ Open.Supports t v a := by
  let _ := Module.compHom V t.toRingHom
  obtain ⟨a,ha,r,v,hv,hs⟩ := h.basis
  refine ⟨a,r,v,ha,?_,fun x => ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun x hx => funext (Fintype.linearIndependent_iff.mp hv x hx)
  obtain ⟨k,hk⟩ := hs x
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hk
  exact ⟨k,u,hu.symm⟩
theorem Data.basis (X : Data R) (h : X.FiniteAt) :
    ∃(a:R) (r:ℕ) (v:Fin r→X.C.H),a≠0 ∧ Open.Supports X.action v a := bounded_basis X.action h

end SharpPeriods.AlgebraicBundleSaturated
