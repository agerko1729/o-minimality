module

public import PeriodRationalSections

@[expose] public section

/-! # Prime divisors of étale coordinates cut out reduced hypersurfaces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleExtension

open scoped TensorProduct
variable {A R : Type} [CommRing A] [CommRing R]
theorem reduced [Algebra A R] [IsDomain A] [Algebra.Etale A R] : IsReduced R := by
  let K := FractionRing A
  let S := K ⊗[A] R
  have := Algebra.FormallyUnramified.isReduced_of_field K S
  let f : R →ₐ[A] S := Algebra.TensorProduct.includeRight
  have hi : Injective f := by
    intro a b he
    obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors A) ((TensorProduct.mk A K R) 1)).mp he
    exact smul_right_injective R (nonZeroDivisors.ne_zero c.property) hc
  exact ⟨fun x hx => hi (by rw [map_zero]; exact (hx.map f).eq_zero)⟩
theorem radical [Algebra A R] [Algebra.Etale A R] (I : Ideal A) [I.IsPrime] :
    (Ideal.map (algebraMap A R) I).IsRadical := by
  apply Ideal.isRadical_iff_quotient_reduced _ |>.mpr
  let D := A ⧸ I
  let S := D ⊗[A] R
  have : IsReduced S := reduced (A := D)
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).toRingEquiv.trans
    (Algebra.TensorProduct.comm A R D).toRingEquiv
  exact ⟨fun x hx => e.injective (by rw [map_zero]; exact (hx.map e).eq_zero)⟩

open RationalEtale RationalFunctions RationalSections
variable [Algebra ℂ R] [Algebra.FiniteType ℂ R]
theorem detects (I : Ideal R) (h : I.IsRadical) {a : R}
    (ha : ∀ x : Pt R, I ≤ RingHom.ker x → x a=0) : a∈I := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
  apply h
  rw [Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro J ⟨hJ,hJ'⟩
  have : J.IsMaximal := hJ'
  obtain ⟨x,hx⟩ := AlgebraicBundleFree.complex_quotient J
  rw [← hx] at hJ ⊢
  exact ha x hJ

theorem divide {n : ℕ} (t : Fin n → R) (h : (read t).toRingHom.Etale) {p : Poly n} (hp : Irreducible p)
    {a : R} (ha : ∀ x : Pt R,x (read t p) = 0 → x a = 0) : read t p ∣ a := by
  let _ := (read t).toRingHom.toAlgebra
  have : Algebra.Etale (Poly n) R := RingHom.etale_algebraMap.mp h
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hr := radical (R := R) (Ideal.span {p})
  rw [Ideal.map_span,image_singleton] at hr
  apply Ideal.mem_span_singleton.mp
  exact detects _ hr (fun x hx => ha x (hx (Ideal.subset_span (mem_singleton _))))

end SharpPeriods.AlgebraicBundleExtension


end

/-! ## Uniqueness from approach along each coordinate axis -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleExtension

open RationalEtale RationalFunctions RationalSections Filter
open scoped Topology AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
    {d : Fin n → Derivation ℂ R R} (h : Variation.Coordinates t d) {f : Pt R → ℂ}
def ray (x : V n) (i : Fin n) (z : ℂ) := x + z • Pi.single i 1
@[simp] theorem origin (x : V n) (i : Fin n) : ray x i 0 = x := by simp [ray]
theorem axis (x : V n) (i : Fin n) : HasDerivAt (ray x i) (Pi.single i 1) 0 := by
  have e := (hasDerivAt_id (0:ℂ)).smul_const (Pi.single i 1 : V n) |>.const_add x
  rw [one_smul] at e
  exact e

def Approach (t : Fin n → R) (f : Pt R → ℂ) :=
  ∀ (x : Pt R) (i : Fin n),∃ (u : Local t x) (p : ℕ → ℂ),
    Tendsto p atTop (𝓝[≠] 0) ∧ Tendsto (fun k => f (u.g (ray (coords t x) i (p k)))) atTop (𝓝 (f x))

theorem scaled (hf : Approach t f) (a b : R) : Approach t (fun x => x a * f x - x b) := by
  intro x i
  obtain ⟨u,p,hp,hu⟩ := hf x i
  have ht : Tendsto (fun k => ray (coords t x) i (p k)) atTop (𝓝 (coords t x)) := by
    have hh := (axis (coords t x) i).continuousAt.tendsto.comp (hp.mono_right nhdsWithin_le_nhds)
    rwa [origin] at hh
  have hg (w : R) : Tendsto (fun k => u.g (ray (coords t x) i (p k)) w) atTop (𝓝 (x w)) := by
    have hh := (u.analytic w).continuousAt.tendsto.comp ht
    rwa [u.center] at hh
  exact ⟨u,p,hp,((hg a).mul hu).sub (hg b)⟩

def support (t : Fin n → R) (f : Pt R → ℂ) : Ideal (Poly n) :=
  ⨅ (x : Pt R) (_ : f x ≠ 0),RingHom.ker (x.comp (read t))
theorem contains (p : Poly n) : p∈support t f ↔ ∀ x, f x ≠ 0 → x (read t p) = 0 := by
  simp only [support,Submodule.mem_iInf];rfl

include h in
theorem stable (hf : Approach t f) (i : Fin n) (q : Poly n) (hq : q∈support t f) :
    MvPolynomial.pderiv i q∈support t f := by
  apply (contains _).mpr
  intro x hx
  obtain ⟨u,p,hp,hu⟩ := hf x i
  let g := fun z => u.g (ray (coords t x) i z) (read t q)
  have hi : HasDerivAt g (x (read t (MvPolynomial.pderiv i q))) 0 := by
    have hz := (u.analytic (read t q)).differentiableAt.hasFDerivAt
    rw [← read_deriv h,← Local.regular h u i]
    exact hz.comp_hasDerivAt_of_eq _ (axis _ i) (origin _ _).symm
  have hg : g 0 = 0 := by unfold g;rw [origin,u.center];exact (contains q).mp hq x hx
  have ht := hi.tendsto_slope_zero.comp hp
  have he : (fun k => (p k)⁻¹ • (g (0 + p k)-g 0)) =ᶠ[atTop] (fun _ => 0) := by
    filter_upwards [hu.eventually_ne hx] with k hk
    have he : g (p k) = 0 := (contains q).mp hq _ hk
    rw [zero_add,he,hg,sub_self,smul_zero]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

include h in
theorem cancel (hf : Approach t f) {p : Poly n} (hp : p ≠ 0) (hz : ∀ x,x (read t p) * f x = 0) :
    ∀ x,f x = 0 := by
  have hh : p ∈ support t f := (contains p).mpr fun x hx => (mul_eq_zero.mp (hz x)).resolve_right hx
  have he := simple _ ((Submodule.ne_bot_iff _).mpr ⟨p,hh,hp⟩) (stable h hf)
  have hq : (1 : Poly n)∈support t f := by rw [he];trivial
  intro x
  by_contra hn
  simpa only [map_one,one_ne_zero] using (contains _).mp hq x hn

end SharpPeriods.AlgebraicBundleExtension


end

/-! ## Removing poles from a generically algebraic function -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleExtension

open RationalEtale RationalFunctions RationalSections Filter
open scoped Topology AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
    {d : Fin n → Derivation ℂ R R} (h : Variation.Coordinates t d) {f : Pt R → ℂ}
variable [Algebra.Smooth ℂ R] (hf : Approach t f)
include h hf in
theorem remove (hg : Generic t f) : ∃! v : R,∀x,f x = x v := by
  have aux (q : Poly n) : q ≠ 0 → q∈ideal t f → Regular f := by
    induction q using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit u hu =>
      intro _ hs
      apply (regular_iff (t := t)).mpr
      rw [(ideal t f).eq_top_of_isUnit_mem hs hu];trivial
    | mul q p hq hp ih =>
      rintro _ ⟨a,ha⟩
      have hd : read t p ∣ a :=
        divide t (SpecializationModules.etale h) hp (fun x hx => by rw [← ha,map_mul,map_mul,hx,zero_mul,zero_mul])
      obtain ⟨b,rfl⟩ := hd
      have hv := cancel h (scaled hf (read t q) b) hp.ne_zero (fun x => by
        rw [mul_sub,← mul_assoc,← map_mul,← map_mul,ha,map_mul,sub_self])
      exact ih hq ⟨b,fun x => sub_eq_zero.mp (hv x)⟩
  obtain ⟨q,hq,hq'⟩ := (Submodule.ne_bot_iff _).mp hg
  obtain ⟨v,hv⟩ := aux q hq' hq
  exact ⟨v,hv,fun a ha => coordinate_ext h (fun x => (ha x).symm.trans (hv x))⟩

end SharpPeriods.AlgebraicBundleExtension


end

/-! ## An ideal nonzero on every open meets the polynomial subalgebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleExtension

open scoped TensorProduct
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [IsDomain A] [Algebra.Etale A R]

theorem principal (I : Ideal R) (hI : ∀ a : R, a ≠ 0 → ∃ b∈I,a*b ≠ 0) :
    ∃ q : A, q ≠ 0 ∧ algebraMap A R q ∈ I := by
  let K := FractionRing A
  let S := K ⊗[A] R
  have : IsReduced S := Algebra.FormallyUnramified.isReduced_of_field K S
  have : Module.Finite K S := Algebra.FormallyUnramified.finite_of_free K S
  let f : R →ₐ[A] S := Algebra.TensorProduct.includeRight
  have hi : Injective f := by
    intro a b he
    obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors A) ((TensorProduct.mk A K R) 1)).mp he
    exact smul_right_injective R (nonZeroDivisors.ne_zero c.property) hc
  have hl (v : S) : ∃ a : R,∃ q : A,q ≠ 0 ∧ q • v = f a := by
    obtain ⟨⟨a,q⟩,e⟩ := IsLocalizedModule.surj (nonZeroDivisors A) ((TensorProduct.mk A K R) 1) v
    exact ⟨a,q.val,nonZeroDivisors.ne_zero q.prop,e⟩
  let J := fun r => (LinearMap.mulLeft K (f r)).ker
  obtain ⟨_,⟨r,hr,rfl⟩,he⟩ := wellFounded_lt.has_min (J '' I) ⟨_,0,I.zero_mem,rfl⟩
  have h : J r = ⊥ := by
    by_contra! hn
    obtain ⟨v,hv,hv'⟩ := (Submodule.ne_bot_iff _).mp hn
    obtain ⟨a,q,hq,hqa⟩ := hl v
    have ha : a ≠ 0 := by
      intro h
      rw [h,map_zero,← IsScalarTower.algebraMap_smul K] at hqa
      exact hv' ((smul_eq_zero.mp hqa).resolve_left (by simpa using hq))
    obtain ⟨b,hb,hab⟩ := hI a ha
    let c := a*b
    have hc : c∈I := I.mul_mem_left _ hb
    have hrc : f r * f c = 0 := by
      change f r * v = 0 at hv
      rw [show c=a*b from rfl,map_mul,← hqa,← mul_assoc,mul_smul_comm,hv,smul_zero,zero_mul]
    have hh : J (r+c) ≤ J r := by
      intro u hu
      change f (r+c) * u = 0 at hu
      rw [map_add] at hu
      change f r * u = 0
      apply sq_eq_zero_iff.mp
      linear_combination (f r * u) * hu - u^2 * hrc
    have hs : ¬ J r ≤ J (r+c) := by
      intro hh
      have hg : f (r+c) * f c = 0 := hh (show f c ∈ J r from hrc)
      rw [map_add,add_mul,hrc,zero_add,← pow_two,sq_eq_zero_iff] at hg
      exact hab (hi (hg.trans (map_zero f).symm))
    exact he _ ⟨r+c,I.add_mem hr hc,rfl⟩ (lt_iff_le_not_ge.mpr ⟨hh,hs⟩)
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp h) 1
  change f r * v = 1 at hv
  obtain ⟨a,q,hq,hqa⟩ := hl v
  have eq : r*a = algebraMap A R q := hi (by
    rw [map_mul,← hqa,mul_smul_comm,hv,f.commutes,Algebra.algebraMap_eq_smul_one])
  exact ⟨q,hq,eq ▸ I.mul_mem_right a hr⟩

end SharpPeriods.AlgebraicBundleExtension


end

/-! ## Recovering the algebraic section from local generic values -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleExtension

open RationalEtale RationalFunctions RationalSections Filter
open scoped Topology AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
    {d : Fin n → Derivation ℂ R R} (h : Variation.Coordinates t d) {f : Pt R → ℂ}

def denominators (f : Pt R → ℂ) : Ideal R where
  carrier := {a | ∃ b : R,∀ x,x a * f x = x b}
  zero_mem' := ⟨0,fun x => by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,fun x => by rw [map_add,map_add,add_mul,ha,hb]⟩
  smul_mem' := by
    rintro r _ ⟨a,ha⟩
    exact ⟨r*a,fun x => by rw [smul_eq_mul,map_mul,map_mul,mul_assoc,ha]⟩

def DenseRegular (f : Pt R → ℂ) :=
  ∀ a : R,a ≠ 0 → ∃ b∈denominators f,a*b ≠ 0

theorem localized (b : R) (c : Localization.Away b)
    (he : ∀ x : Pt (Localization.Away b),f (x.comp (IsScalarTower.toAlgHom ℂ R _)) = x c) :
    ∃ l : ℕ,b^(l+1)∈denominators f := by
  obtain ⟨l,u,hu⟩ := IsLocalization.Away.surj b c
  refine ⟨l,b*u,fun x => ?_⟩
  rw [map_mul,map_pow,pow_succ',mul_assoc]
  by_cases hx : x b = 0
  · rw [hx,zero_mul,zero_mul]
  let y : Pt (Localization.Away b) := IsLocalization.Away.liftAlgHom b (isUnit_iff_ne_zero.mpr hx)
  have e (a) : y (algebraMap R _ a) = x a := IsLocalization.Away.lift_eq _ (isUnit_iff_ne_zero.mpr hx) _
  have ht : y.comp (IsScalarTower.toAlgHom ℂ R _) = x := AlgHom.ext e
  have hy := he y
  rw [ht] at hy
  have hg := congrArg y hu
  rw [map_mul,map_pow,e,e,← hy,mul_comm] at hg
  rw [hg]

include h in
theorem generic [Algebra.Smooth ℂ R] (hf : DenseRegular f) : Generic t f := by
  let _ := (read t).toRingHom.toAlgebra
  have : Algebra.Etale (Poly n) R := RingHom.etale_algebraMap.mp (SpecializationModules.etale h)
  obtain ⟨q,hq,hf⟩ := principal (A := Poly n) (denominators f) hf
  exact (Submodule.ne_bot_iff _).mpr ⟨q,hf,hq⟩

include h in
theorem extend [Algebra.Smooth ℂ R] (hg : DenseRegular f) (ha : Approach t f) :
    ∃! v : R,∀x,f x = x v := remove h ha (generic h hg)

structure Claims : Prop where
  algebraic : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] (n : ℕ)
    (t : Fin n → R) (d : Fin n → Derivation ℂ R R) (f : Pt R → ℂ),
    Variation.Coordinates t d → DenseRegular f → Approach t f → ∃! v : R,∀ x,f x = x v

theorem verified : Claims where
  algebraic _ _ _ _ _ _ _ _ h hf ha := extend h hf ha

end SharpPeriods.AlgebraicBundleExtension
