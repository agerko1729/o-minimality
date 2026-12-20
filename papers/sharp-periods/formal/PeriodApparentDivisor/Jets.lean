module

public import Mathlib.RingTheory.Derivation.Basic
public import PeriodRationalSections.Horizontal
public import PeriodVeryGeneral.Theorem

@[expose] public section

/-!
# Products of transverse equations with no common components
-/

namespace SharpPeriods.ApparentDivisor

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Vanishing jets on a reduced divisor
-/

section dJet

open scoped Classical
variable {K A : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A]

structure Transverse (p : A) (d : Derivation K A A) : Prop where
  regular : IsRegular p
  reduced : (Ideal.span {p}).radical = Ideal.span {p}
  cancel : ∀ a, p ∣ d p * a → p ∣ a

variable {p : A} {d : Derivation K A A}

theorem Transverse.step (h : Transverse p d) (l : ℕ) (a : A)
    (ha : p ^ (l+1) ∣ a) (hd : p ^ (l+1) ∣ d a) : p ^ (l+2) ∣ a := by
  obtain ⟨b,rfl⟩ := ha
  obtain ⟨c,hc⟩ := hd
  rw [d.leibniz,d.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,smul_eq_mul,
    nsmul_eq_mul,smul_eq_mul,pow_succ] at hc
  have he : ((l+1 : ℕ) : A) * (d p * b) = p * (c - d b) := by
    apply (h.regular.pow l).left
    linear_combination hc
  have hu : IsUnit ((l+1 : ℕ) : A) := by
    rw [← map_natCast (algebraMap K A)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l))).map _
  obtain ⟨u,hu'⟩ := h.cancel b (hu.dvd_mul_left.mp ⟨_,he⟩)
  exact ⟨u,by rw [hu',← mul_assoc,← pow_succ]⟩

theorem Transverse.jets (h : Transverse p d) (l : ℕ) (a : A)
    (ha : ∀ i < l, p ∣ d^[i] a) : p^l ∣ a := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    cases l with
    | zero => simpa using ha 0 (by omega)
    | succ l =>
      apply h.step l a (ih a fun i hi => ha i (by omega))
      exact ih (d a) fun i hi => ha (i+1) (by omega)

end dJet

/-!
## Pointwise bounded poles give a uniform denominator bound
-/

section dUniform

open scoped Classical
variable {K A : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {p : A} {d : Derivation K A A} {J : Type} [Countable J]

theorem Transverse.uniform (h : Transverse p d) (l : ℕ → J → ℕ) (a : ℕ → J → A)
    (he : ∀ x : A →ₐ[K] K, x p = 0 → x (d p) ≠ 0 →
      ∀ᶠ k : ℕ in atTop, ∀ j i, i < l k j → x (d^[i] (a k j)) = 0) :
    ∀ᶠ k : ℕ in atTop, ∀ j, p ^ l k j ∣ a k j := by
  let f (k : ℕ) (v : Σ j, Fin (l k j)) := d p * d^[v.2.val] (a k v.1)
  have hv : ∀ x : A →ₐ[K] K, Ideal.span {p} ≤ RingHom.ker x →
      ∀ᶠ k : ℕ in atTop, ∀ z ∈ range (f k), x z = 0 := by
    intro x hx
    by_cases hp : x (d p) = 0
    · exact .of_forall fun _ _ ⟨v,hv⟩ => by rw [← hv,show f _ _ = _ * _ from rfl,map_mul,hp,zero_mul]
    · filter_upwards [he x (hx (Ideal.subset_span (mem_singleton _))) hp] with k hk z hz
      obtain ⟨⟨j,i⟩,rfl⟩ := hz
      exact (map_mul x _ _).trans (by rw [hk j i.val i.isLt,mul_zero])
  filter_upwards [VeryGeneral.uniform (Ideal.span {p}) _ (fun k => countable_range (f k)) hv] with k hk j
  refine h.jets _ _ fun i hi => h.cancel _ (Ideal.mem_span_singleton.mp ?_)
  rw [← h.reduced]
  exact hk ⟨⟨j,i,hi⟩,rfl⟩

end dUniform

/-!
## Divisibility after flat and étale base change
-/

section dPull

open scoped Classical TensorProduct
variable {B A : Type} [CommRing B] [CommRing A] [Algebra B A]

theorem exact_mul [Module.Flat B A] (p : B) (L : Type) [CommRing L] [Algebra B L]
    (h : ∀ x, algebraMap B L x = 0 ↔ p ∣ x) (a : A) :
    Algebra.TensorProduct.includeRight (A := L) (R := B) a = 0 ↔ algebraMap B A p ∣ a := by
  let f := LinearMap.mulLeft B p
  let g := Algebra.linearMap B L
  have he : Exact f g := fun x => (h x).trans ⟨fun ⟨z,hz⟩ => ⟨z,hz.symm⟩,fun ⟨z,hz⟩ => ⟨z,hz.symm⟩⟩
  let e := TensorProduct.lid B A
  have hf (z : A) : f.rTensor A (e.symm z) = e.symm (algebraMap B A p * z) := by
    apply e.injective
    simp [e,f,Algebra.smul_def]
  have hg : g.rTensor A (e.symm a) = Algebra.TensorProduct.includeRight a := by
    simp [e,g,Algebra.TensorProduct.includeRight_apply]
  rw [← hg,Module.Flat.rTensor_exact A he]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨b,rfl⟩ := e.symm.surjective z
    rw [hf] at hz
    exact ⟨b,e.symm.injective hz.symm⟩
  · rintro ⟨b,rfl⟩
    exact ⟨e.symm b,hf b⟩

theorem etale_prime [IsDomain B] [Algebra.Etale B A] (p : B) (hp : Prime p) :
    (Ideal.span {algebraMap B A p}).radical = Ideal.span {algebraMap B A p} ∧
    ∀ q : B, ¬p ∣ q → ∀ x : A, algebraMap B A p ∣ algebraMap B A q * x → algebraMap B A p ∣ x := by
  let I := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let L := FractionRing (B ⧸ I)
  have h (x : B) : algebraMap B L x = 0 ↔ p ∣ x := by
    rw [IsScalarTower.algebraMap_apply B (B ⧸ I) L,← map_zero (algebraMap (B ⧸ I) L),
      (IsFractionRing.injective (B ⧸ I) L).eq_iff,Ideal.Quotient.algebraMap_eq,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  let S := L ⊗[B] A
  have := Algebra.FormallyUnramified.isReduced_of_field L S
  let f : A →ₐ[B] S := Algebra.TensorProduct.includeRight
  have he (x : A) : algebraMap B A p ∣ x ↔ f x = 0 := (exact_mul p L h x).symm
  constructor
  · apply le_antisymm _ Ideal.le_radical
    rintro x ⟨k,hk⟩
    rw [Ideal.mem_span_singleton,he,map_pow] at hk
    exact Ideal.mem_span_singleton.mpr ((he x).mpr (IsNilpotent.eq_zero ⟨_,hk⟩))
  · intro q hq x hx
    have hu : IsUnit (f (algebraMap B A q)) := by
      rw [AlgHom.commutes,IsScalarTower.algebraMap_apply B L S]
      exact (isUnit_iff_ne_zero.mpr ((h q).not.mpr hq)).map _
    rw [he,map_mul] at hx
    exact (he x).mpr (hu.mul_left_cancel (by rw [hx,mul_zero]))

end dPull

/-!
## Products of transverse equations with no common components
-/

section dMul

open scoped Classical
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {p q a : A} {d : Derivation K A A}

theorem reverse_cancel (hr : IsRegular p) (h : ∀ b, p ∣ q * b → p ∣ b)
    (ha : q ∣ p * a) : q ∣ a := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨c,rfl⟩ := h b ⟨a,hb.symm⟩
  exact ⟨c,hr.left (hb.trans (mul_left_comm _ _ _))⟩

theorem combine (h : ∀ b, p ∣ q * b → p ∣ b) (ha : p ∣ a) (hb : q ∣ a) : p*q ∣ a := by
  obtain ⟨b,rfl⟩ := hb
  obtain ⟨c,rfl⟩ := h b ha
  exact ⟨c,by ring⟩

theorem Transverse.factor (hp : Transverse p d) (h : ∀ b, p ∣ q * b → p ∣ b)
    (ha : p*q ∣ d (p*q) * a) : p ∣ a := by
  apply hp.cancel a
  apply h
  have he : p ∣ d (p*q) * a := dvd_trans (dvd_mul_right _ _) ha
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,add_mul,mul_assoc,mul_assoc] at he
  exact (dvd_add_right (dvd_mul_right _ _)).mp he

theorem Transverse.mul (hp : Transverse p d) (hq : Transverse q d)
    (h : ∀ b, p ∣ q * b → p ∣ b) : Transverse (p*q) d where
  regular := hp.regular.mul hq.regular
  reduced := by
    apply le_antisymm _ Ideal.le_radical
    rintro a ⟨l,hl⟩
    rw [Ideal.mem_span_singleton] at hl ⊢
    apply combine h
    · rw [← Ideal.mem_span_singleton,← hp.reduced]
      exact ⟨l,Ideal.mem_span_singleton.mpr (dvd_trans (dvd_mul_right _ _) hl)⟩
    · rw [← Ideal.mem_span_singleton,← hq.reduced]
      exact ⟨l,Ideal.mem_span_singleton.mpr (dvd_trans (dvd_mul_left _ _) hl)⟩
  cancel a ha := combine h (hp.factor h ha) (hq.factor (fun _ => reverse_cancel hp.regular h)
    (by rwa [mul_comm q p]))

theorem Transverse.one (d : Derivation K A A) : Transverse 1 d where
  regular := isUnit_one.isRegular
  reduced := by simp
  cancel _ _ := one_dvd _

end dMul

end
end SharpPeriods.ApparentDivisor
