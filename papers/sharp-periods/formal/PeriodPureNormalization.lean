module

public import PeriodPureNormalization.Extension

@[expose] public section

/-! # Linear Noether normalization for standard graded complex domains -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureNormalization
open MvPolynomial
variable {I R A:Type} [Fintype I] [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] {d:ℕ}

variable (𝒜:ℕ→Submodule ℂ R) (p:I→R) {n:ℕ}

variable [IsDomain R]

omit [Fintype I] [IsDomain R] in
theorem System.dimension (v:Surjective (eval p)) (s:System 𝒜 p n) (h:Injective (eval s.q)):ringKrullDim R=n:=by
  let _:=s.alg
  have:=s.extension v
  have e:ringKrullDim (System.U n)=n:=by
    have z:ringKrullDim ℂ=0:=Order.krullDim_eq_zero_of_unique
    simp [System.U,Poly,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,z]
  have f:StrictMono (PrimeSpectrum.comap (algebraMap (System.U n) R)):=by
    intro x y t
    exact Ideal.IsIntegral.under_lt_under (R:=System.U n) (show x.asIdeal<y.asIdeal from t)
  exact le_antisymm ((Order.krullDim_le_of_strictMono _ f).trans e.le)
    (SpecializationDimension.dim_ascend (System.U n) R h e.ge)

variable [GradedRing 𝒜] (u:∀i,p i∈𝒜 1) (v:Surjective (eval p))
include u v

theorem normalization : ∃(n:ℕ)(s:System 𝒜 p n),Injective (eval s.q) ∧ ringKrullDim R=n ∧ Algebra.trdeg ℂ R=n:=by
  obtain ⟨n,s,h⟩:=project 𝒜 p u
  exact ⟨n,s,h,s.dimension 𝒜 p v h,s.degree_eq v h⟩

theorem chooseSystem (k:ℕ) (h:ringKrullDim R=k ∨ Algebra.trdeg ℂ R=k):
    ∃s:System 𝒜 p k,Injective (eval s.q):=by
  obtain ⟨n,s,a,b,c⟩:=normalization 𝒜 p u v
  have e:n=k:=by
    rcases h with h|h
    · exact Nat.cast_injective (b.symm.trans h)
    exact Nat.cast_injective (c.symm.trans h)
  subst k
  exact ⟨s,a⟩

omit u v in
structure Claims:Prop where
  normalization : ∀{I R:Type} [Fintype I] [CommRing R] [Algebra ℂ R] [IsDomain R]
    (𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜] (p:I→R), (∀i,p i∈𝒜 1) → Surjective (eval p) →
    ∃(n:ℕ)(s:System 𝒜 p n),Injective (eval s.q) ∧ ringKrullDim R=n ∧ Algebra.trdeg ℂ R=n ∧
    (letI:=s.alg;Algebra.IsIntegral (System.U n) R)

omit u v in
theorem verified:Claims where
  normalization 𝒜 _ p u v:=by
    obtain ⟨n,s,a,b,c⟩:=normalization 𝒜 p u v
    exact ⟨n,s,a,b,c,s.extension v⟩

end SharpPeriods.PureNormalization
