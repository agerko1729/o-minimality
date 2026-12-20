module

public import PeriodSpecializationNearby.Variation

@[expose] public section

/-!
# The exact differential specialization and its nilpotent operator
-/

namespace SharpPeriods.SpecializationNearby

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGrades

set_option autoImplicit false

noncomputable section

structure Claims : Prop where
  arithmetic : SpecializationGrades.Claims
  pair : ∀ {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    {n : ℕ} {P : Weyl K (n+1) M} (A : KM P) (a : ℚ),
    IsNilpotent (residue A a) ∧ (piece A a).Invariant (residue A a) ∧
    AlgebraicBundlePush.Linear (piece A a) (piece A (a+1)) (X A a) ∧
    AlgebraicBundlePush.Linear (piece A (a+1)) (piece A a) (D A a) ∧
    (D A a).comp (X A a) = residue A a + (a:K) • 1 ∧
    (X A a).comp (D A a) = residue A (a+1) + (a:K) • 1 ∧
    (a ≠ 0 → Bijective (X A a) ∧ Bijective (D A a))
  morphism : ∀ {K M N : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {n : ℕ} {P : Weyl K (n+1) M} {Q : Weyl K (n+1) N}
    (A : KM P) (B : KM Q) (f : M →ₗ[K] N) (h : AlgebraicBundlePush.Linear P Q f) (a : ℚ),
    let m := induced A B h a
    AlgebraicBundlePush.Linear (piece A a) (piece B a) m ∧
    (residue B a).comp m = m.comp (residue A a) ∧
    (Injective f → Injective m) ∧ (Surjective f → Surjective m)
  exact_sequence : ∀ {K M N U : Type} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup U] [Module K U]
    {n : ℕ} {P : Weyl K (n+1) M} {Q : Weyl K (n+1) N} {R : Weyl K (n+1) U}
    (A : KM P) (B : KM Q) (C : KM R) (f : M →ₗ[K] N) (g : N →ₗ[K] U)
    (hf : AlgebraicBundlePush.Linear P Q f) (hg : AlgebraicBundlePush.Linear Q R g),
    f.range = g.ker → ∀ a, (induced A B hf a).range = (induced B C hg a).ker

theorem verified : Claims where
  arithmetic := SpecializationGrades.verified
  pair A a := ⟨nilpotent A a,invariant A a,linear_x A a,linear_d A a,dx A a,xd A a,nonzero A a⟩
  morphism A B _ h a := ⟨horizontal A B h a,natural A B h a,injective A B h a,onto A B h a⟩
  exact_sequence A B C _ _ h g := exact_sequence A B C h g

end
end SharpPeriods.SpecializationNearby
