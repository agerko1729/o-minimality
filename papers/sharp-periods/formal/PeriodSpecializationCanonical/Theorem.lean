module

public import PeriodSpecializationCanonical.Strict

@[expose] public section

/-!
# Existence, uniqueness and strict morphisms
-/

namespace SharpPeriods.SpecializationCanonical

open Set Function AlgebraicBundleGrowth SpecializationGraded SpecializationInitial SpecializationRoots SpecializationTails SpecializationOperators

set_option autoImplicit false

noncomputable section

structure Claims : Prop where
  spectral : SpecializationRoots.Claims
  rational : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
    [CharZero K] [IsAlgClosed K] [Uncountable K], P.Holonomic → SpecializationCenter.Criterion P → Nonempty (KM P)
  unique : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
    (A : KM P) [CharZero K] (B : KM P), A.V = B.V
  coordinate : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
    (A : KM P) [CharZero K] {a : ℚ}, 0 < a → (A.V a).map (P.x 0) = A.V (a+1) ∧ Set.InjOn (P.x 0) (A.V a)
  strict : ∀ {K M N : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {n : ℕ} {P : Weyl K (n+1) M} {Q : Weyl K (n+1) N}
    (A : KM P) (B : KM Q) (f : M →ₗ[K] N), AlgebraicBundlePush.Linear P Q f →
    ∀ a, (A.V a).map f = f.range ⊓ B.V a

theorem verified : Claims where
  spectral := SpecializationRoots.verified
  rational := @exists_filtration
  unique := @KM.unique
  coordinate A _ _ h := ⟨A.equality h,A.injective h⟩
  strict A B _ h a := A.strict B h a

end
end SharpPeriods.SpecializationCanonical
