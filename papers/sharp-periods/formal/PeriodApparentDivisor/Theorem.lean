module

public import PeriodApparentDivisor.Jets

@[expose] public section

/-!
# Transverse tests after principal shrinking
-/

namespace SharpPeriods.ApparentDivisor

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Constant directional derivatives and generic transversality
-/

section dDir

open RationalFunctions RationalEtale
open scoped Classical
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
  {t : Fin n → A} (d : Fin n → Derivation ℂ A A)

def direction := Fintype.linearCombination ℂ d

theorem direction_apply (v : Fin n → ℂ) (a : A) :
    direction d v a = ∑ i, v i • d i a := by
  change Derivation.coeFnAddMonoidHom (∑ i, v i • d i) a = _
  rw [map_sum,Finset.sum_apply]
  rfl

theorem direction_single (i : Fin n) : direction d (Pi.single i 1) = d i := by
  ext a
  simp [direction_apply,Pi.single_apply,ite_smul]

variable {d}
theorem read_direction (h : Variation.Coordinates t d) (v : Fin n → ℂ) (p : Poly n) :
    direction d v (read t p) = read t (direction MvPolynomial.pderiv v p) := by
  simp only [direction_apply,RationalSections.read_deriv h,map_sum,map_smul]

theorem some_partial (p : Poly n) (hp : Prime p) : ∃ i, ¬p ∣ MvPolynomial.pderiv i p := by
  by_contra! h
  apply hp.not_isUnit
  rw [← Ideal.span_singleton_eq_top]
  apply RationalSections.simple _ (Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero)
  intro i a ha
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [Ideal.mem_span_singleton,MvPolynomial.pderiv_mul]
  exact dvd_add (dvd_mul_of_dvd_left (h i) _) (dvd_mul_right _ _)

def tangent (p : Poly n) : Submodule ℂ (Fin n → ℂ) :=
  ((Ideal.span {p}).restrictScalars ℂ).comap (Fintype.linearCombination ℂ (fun i => MvPolynomial.pderiv i p))

theorem mem_tangent (p : Poly n) (v : Fin n → ℂ) :
    v ∈ tangent p ↔ p ∣ direction MvPolynomial.pderiv v p := by
  rw [direction_apply,← Ideal.mem_span_singleton]
  rfl

theorem prime_dirs (p : Poly n) (hp : Prime p) :
    Dense ((tangent p : Set (Fin n → ℂ))ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl,← not_nonempty_iff_eq_empty]
  intro h
  obtain ⟨i,hi⟩ := some_partial p hp
  have hm : Pi.single i 1 ∈ tangent p := by
    rw [(tangent p).eq_top_of_nonempty_interior' h]
    trivial
  rw [mem_tangent,direction_single] at hm
  exact hi hm

end dDir

/-!
## Reduced transverse equations for polynomial denominators
-/

section dFactor

open RationalFunctions RationalEtale
open scoped Classical
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
  {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)
include h

theorem regular {p : Poly n} (hp : p ≠ 0) : IsRegular (read t p) := by
  let _ : Algebra (Poly n) A := (read t).toRingHom.toAlgebra
  have : Algebra.Etale (Poly n) A := RingHom.etale_algebraMap.mp (SpecializationModules.etale h)
  have hx : IsLeftRegular (read t p) := by
    intro x y he
    exact smul_right_injective A hp he
  exact ⟨hx,fun x y he => hx ((mul_comm _ x).trans (he.trans (mul_comm y _)))⟩

theorem prime_transverse (p : Poly n) (hp : Prime p) {v : Fin n → ℂ} (hv : v ∉ tangent p) :
    Transverse (read t p) (direction d v) := by
  let _ : Algebra (Poly n) A := (read t).toRingHom.toAlgebra
  have : Algebra.Etale (Poly n) A := RingHom.etale_algebraMap.mp (SpecializationModules.etale h)
  obtain ⟨hr,hc⟩ := etale_prime (A := A) p hp
  refine ⟨regular h hp.ne_zero,hr,?_⟩
  rw [read_direction h]
  exact hc _ ((mem_tangent ..).not.mp hv)

theorem directions (f : Poly n) (hf : f ≠ 0) :
    ∃ (p : Poly n) (l : ℕ) (s : Set (Fin n → ℂ)), p ≠ 0 ∧ f ∣ p^l ∧ Dense s ∧
      ∀ v ∈ s, Transverse (read t p) (direction d v) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ x hu =>
    exact ⟨1,0,univ,one_ne_zero,hu.dvd,dense_univ,fun v _ => by rw [map_one]; exact .one _⟩
  | h₃ a b ha hb ih =>
    obtain ⟨p,l,s,hp,hl,hs,ht⟩ := ih ha
    by_cases he : b ∣ p
    · exact ⟨p,l+1,s,hp,by rw [pow_succ']; exact mul_dvd_mul he hl,hs,ht⟩
    refine ⟨b*p,l+1,(tangent b : Set (Fin n → ℂ))ᶜ ∩ s,mul_ne_zero hb.ne_zero hp,?_,
      (prime_dirs b hb).inter_of_isOpen_left hs (tangent b).closed_of_finiteDimensional.isOpen_compl,?_⟩
    · rw [mul_pow,pow_succ' b,pow_succ p]
      exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_left hl _)
    · intro v hv
      rw [map_mul]
      let _ : Algebra (Poly n) A := (read t).toRingHom.toAlgebra
      have : Algebra.Etale (Poly n) A := RingHom.etale_algebraMap.mp (SpecializationModules.etale h)
      exact (prime_transverse h b hb hv.1).mul (ht v hv.2) ((etale_prime (A := A) b hb).2 p he)

end dFactor

/-!
## Principal shrinking onto transverse coordinates
-/

section dShrink

open RationalFunctions RationalEtale
open scoped Classical TensorProduct
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
  {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (h : Variation.Coordinates t d)
include h

theorem multiple {q : A} (hq : IsRegular q) : ∃ f : Poly n, f ≠ 0 ∧ q ∣ read t f := by
  let B := Poly n
  let _ : Algebra B A := (read t).toRingHom.toAlgebra
  have : Algebra.Etale B A := RingHom.etale_algebraMap.mp (SpecializationModules.etale h)
  let L := FractionRing B
  let S := L ⊗[B] A
  have : Module.Finite L S := Algebra.FormallyUnramified.finite_of_free L S
  let i : A →ₐ[B] S := Algebra.TensorProduct.includeRight
  let j := (TensorProduct.mk B L A) 1
  have hi : Injective i := by
    intro a b he
    obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors B) j).mp he
    exact smul_right_injective A (nonZeroDivisors.ne_zero c.property) hc
  have hj (z : S) : ∃ f : B, f ≠ 0 ∧ ∃ a : A, f • z = i a := by
    obtain ⟨⟨a,c⟩,he⟩ := IsLocalizedModule.surj (nonZeroDivisors B) j z
    exact ⟨c.val,nonZeroDivisors.ne_zero c.property,a,he⟩
  let Q := LinearMap.mulLeft L (i q)
  have he : Injective Q := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨f,hf,a,ha⟩ := hj z
    change i q * z = 0 at hz
    have ha' : a = 0 := by
      apply hq.left
      apply hi
      change i (q*a) = i (q*0)
      rw [map_mul,← ha,mul_smul_comm,hz,smul_zero,mul_zero,map_zero]
    apply smul_right_injective S hf
    exact ha.trans (by rw [ha',map_zero]; exact (smul_zero _).symm)
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_injective he 1
  obtain ⟨f,hf,a,ha⟩ := hj z
  refine ⟨f,hf,a,hi ?_⟩
  change i (algebraMap B A f) = i (q*a)
  rw [AlgHom.commutes,map_mul,← ha,mul_smul_comm,show i q * z = 1 from hz,Algebra.algebraMap_eq_smul_one]

theorem poly_shrink {q : A} (hq : IsRegular q) :
    ∃ (p : Poly n) (l : ℕ) (v : Finset (Fin n → ℂ)), p ≠ 0 ∧ q ∣ read t p ^l ∧
      Submodule.span ℂ (v : Set (Fin n → ℂ)) = ⊤ ∧ ∀ a ∈ v, Transverse (read t p) (direction d a) := by
  obtain ⟨f,hf,hq'⟩ := multiple h hq
  obtain ⟨p,l,s,hp,hl,hs,ht⟩ := directions h f hf
  have he : Submodule.span ℂ s = ⊤ := by
    apply top_unique
    intro x _
    exact closure_minimal Submodule.subset_span (Submodule.span ℂ s).closed_of_finiteDimensional (hs x)
  obtain ⟨v,hv,he'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) s).mp (IsNoetherian.noetherian _)
  refine ⟨p,l,v,hp,?_,he'.symm.trans he,fun a ha => ht a (hv ha)⟩
  rw [← map_pow]
  exact hq'.trans (map_dvd (read t) hl)

end dShrink

/-!
## Transverse tests after principal shrinking
-/

section dTheorem

open RationalEtale
open scoped Classical
variable {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
  {t : Fin n → A} {d : Fin n → Derivation ℂ A A}

theorem shrink (h : Variation.Coordinates t d) {q : A} (hq : IsRegular q) :
    ∃ (p : A) (l : ℕ) (v : Finset (Fin n → ℂ)), IsRegular p ∧ q ∣ p^l ∧
      Submodule.span ℂ (v : Set (Fin n → ℂ)) = ⊤ ∧ ∀ a ∈ v, Transverse p (direction d a) := by
  obtain ⟨p,l,v,hp,hr,hs,ht⟩ := poly_shrink h hq
  exact ⟨read t p,l,v,regular h hp,hr,hs,ht⟩

def Claims : Prop :=
  ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (t : Fin n → A) (d : Fin n → Derivation ℂ A A), Variation.Coordinates t d →
    ∀ q : A, IsRegular q → ∃ (p : A) (l : ℕ) (v : Finset (Fin n → ℂ)),
    IsRegular p ∧ q ∣ p^l ∧ Submodule.span ℂ (v : Set (Fin n → ℂ)) = ⊤ ∧
    ∀ a ∈ v, Transverse p (direction d a)

theorem verified : Claims := @shrink

end dTheorem

end
end SharpPeriods.ApparentDivisor
