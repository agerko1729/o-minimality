module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization

@[expose] public section

/-!
# Eliminating an additional polynomial variable
-/

namespace SharpPeriods.SpecializationDimension

open Function

set_option autoImplicit false

noncomputable section

/-!
## Lifting chains of primes along an integral embedding
-/

section Going

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (h : Injective (algebraMap A B))

include h in
theorem ascend (p : LTSeries (PrimeSpectrum A)) :
    ∃ q : LTSeries (PrimeSpectrum B), q.length = p.length ∧ q.last.asIdeal.under A = p.last.asIdeal := by
  induction p using RelSeries.inductionOn' with
  | singleton x =>
    have hh : (⊥ : Ideal B).under A ≤ x.asIdeal := by
      intro a ha
      have hz := h (show algebraMap A B a = algebraMap A B 0 from ha.trans (map_zero _).symm)
      exact hz ▸ x.asIdeal.zero_mem
    obtain ⟨q,_,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal ⊥ hh
    refine ⟨RelSeries.singleton _ ⟨q,hq⟩,rfl,?_⟩
    simpa using he
  | snoc p x hpx ih =>
    obtain ⟨q,hq,he⟩ := ih
    have hs : p.last.asIdeal < x.asIdeal := hpx
    obtain ⟨w,hw,hw',hu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal q.last.asIdeal (he.le.trans hs.le)
    have hn : q.last.asIdeal ≠ w := by intro e; rw [e,hu] at he; exact hs.ne' he
    refine ⟨q.snoc ⟨w,hw'⟩ (lt_of_le_of_ne hw hn),?_,?_⟩
    · simp [hq]
    · simpa using hu

include h in
theorem dim_ascend {n : ℕ} (hn : n ≤ ringKrullDim A) : n ≤ ringKrullDim B := by
  obtain ⟨p,hp⟩ := Order.le_krullDim_iff.mp hn
  obtain ⟨q,hq,_⟩ := ascend A B h p
  exact Order.le_krullDim_iff.mpr ⟨q,hq.trans hp⟩

end Going

/-!
## Noether normalization bounds polynomial embeddings by Krull dimension
-/

section Domain

variable (k B : Type) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
  {n : ℕ}

theorem normalize : ∃ m : ℕ, Algebra.trdeg k B = m ∧ m ≤ ringKrullDim B := by
  obtain ⟨m,f,hf,hg⟩ := exists_integral_inj_algHom_of_fg k B
  let A := MvPolynomial (Fin m) k
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.IsIntegral A B := ⟨hg⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  refine ⟨m,?_,dim_ascend A B hf ?_⟩
  · rw [← trdeg_add_eq k A,trdeg_eq_zero (R := A),add_zero]
    simp [A,MvPolynomial.trdeg_of_isDomain]
  · simp only [A,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,Nat.card_fin]
    exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial

theorem domain (f : MvPolynomial (Fin n) k →ₐ[k] B) (hf : Injective f) : n ≤ ringKrullDim B := by
  obtain ⟨m,hm,hd⟩ := normalize k B
  have hk := trdeg_le_of_injective f hf
  simp [MvPolynomial.trdeg_of_isDomain,hm] at hk
  exact le_trans (Nat.cast_le.mpr hk) hd

end Domain

/-!
## The same dimension inequality for a nonreduced affine algebra
-/

section General

variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem prime [IsDomain A] (f : A →ₐ[k] B) (h : Injective f) :
    ∃ p : Ideal B, p.IsPrime ∧ Injective ((Ideal.Quotient.mkₐ k p).comp f) := by
  let S := (nonZeroDivisors A).map f.toMonoidHom
  have hs : Disjoint ((⊥ : Ideal B) : Set B) (S : Set B) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨x,hx',rfl⟩
    exact nonZeroDivisors.ne_zero hx' (h (hx.trans (map_zero _).symm))
  obtain ⟨p,hp,_,hv⟩ := Ideal.exists_le_prime_disjoint ⊥ S hs
  refine ⟨p,hp,(injective_iff_map_eq_zero _).mpr fun x hx => ?_⟩
  by_contra hh
  exact Set.disjoint_left.mp hv (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    (show f x ∈ S from ⟨x,mem_nonZeroDivisors_of_ne_zero hh,rfl⟩)

theorem lower [Algebra.FiniteType k B] {n : ℕ} (f : MvPolynomial (Fin n) k →ₐ[k] B) (h : Injective f) :
    n ≤ ringKrullDim B := by
  obtain ⟨p,hp,hf⟩ := prime f h
  exact (domain k (B ⧸ p) _ hf).trans (ringKrullDim_le_of_surjective _ (Ideal.Quotient.mk_surjective (I := p)))

end General

/-!
## Eliminating an additional polynomial variable
-/

section Single

variable {k A B : Type} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra.FiniteType k B] {n : ℕ}

/-- Any one extra function beyond the n independent coordinates
satisfies a polynomial relation with coefficients from the base. -/
theorem relation (c : MvPolynomial (Fin n) k →ₐ[k] A) (hc : Injective c)
    (h : ringKrullDim B ≤ n) (f : Polynomial A →ₐ[k] B) :
    ∃ p : Polynomial A, p ≠ 0 ∧ f p = 0 := by
  by_contra! hn
  have hf : Injective f := (injective_iff_map_eq_zero _).mpr (fun p hp => by contrapose! hp; exact hn p hp)
  let g := Polynomial.mapAlgHom c
  let e := MvPolynomial.finSuccEquiv k n
  have he : Injective g := Polynomial.map_injective _ hc
  have hh := lower (f.comp (g.comp e.toAlgHom)) (hf.comp (he.comp e.injective))
  exact (Nat.not_succ_le_self n) (Nat.cast_le.mp (hh.trans h))

end Single

end
end SharpPeriods.SpecializationDimension
