module

public import PeriodAlgebraicBundlePush.Complex
public import PeriodSpecializationImage.Extension

@[expose] public section

/-!
# Arithmeticity of the cohomology of any iterated affine direct image
-/

namespace SharpPeriods.SpecializationImage

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Conic Frobenius relations on cohomology after every relative differential
-/

section mComplex

open AlgebraicBundlePush.Complex
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem cohomology (C : AlgebraicBundlePush.Complex K n) (h : Criterion C.ops) : Criterion C.op :=
  quotient C.cls C.act C.onto (submodule C.Z.subtype C.z_linear Subtype.val_injective h)

theorem projection (C : AlgebraicBundlePush.Complex K (n+1)) (h : Criterion C.op) : Criterion C.cone.op :=
  extension C.into C.out C.linear_into C.linear_out C.sequence.ge
    (SpecializationPush.cokernel C.op h) (SpecializationPush.kernel C.op h)

theorem direct (n r : ℕ) (C : AlgebraicBundlePush.Complex K (n+r)) (h : Criterion C.op) :
    Criterion (push n r C).op := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih _ (projection C h)

theorem direct_terms (n r : ℕ) (C : AlgebraicBundlePush.Complex K (n+r)) (h : Criterion C.ops) :
    Criterion (push n r C).op := direct n r C (cohomology C h)

variable {M : Type} [AddCommGroup M] [Module K M]

theorem initial (P : Weyl K n M) (h : Criterion P) : Criterion (zero P).op := cohomology (zero P) h

theorem deRham (n r : ℕ) (P : Weyl K (n+r) M) (h : Criterion P) :
    Criterion (AlgebraicBundlePush.Complex.deRham n r P).op := direct_terms n r (zero P) h

end mComplex

/-!
## Arithmeticity of the cohomology of any iterated affine direct image
-/

section mClaims

structure Claims : Prop where
  extension : ∀ (K M N U : Type) [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup U] [Module K U] (n : ℕ)
    (P : Weyl K n M) (Q : Weyl K n N) (T : Weyl K n U) (f : M →ₗ[K] N) (g : N →ₗ[K] U),
    AlgebraicBundlePush.Linear P Q f → AlgebraicBundlePush.Linear Q T g → g.ker ≤ f.range →
    Criterion P → Criterion T → Criterion Q
  direct : ∀ (K : Type) [Field K] [CharZero K] (n r : ℕ) (C : AlgebraicBundlePush.Complex K (n+r)),
    Criterion C.op → Criterion (AlgebraicBundlePush.Complex.push n r C).op
  relative : ∀ (K M : Type) [Field K] [CharZero K] [AddCommGroup M] [Module K M] (n r : ℕ)
    (P : Weyl K (n+r) M), Criterion P → Criterion (AlgebraicBundlePush.Complex.deRham n r P).op

theorem verified : Claims where
  extension _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g hf hg he hp ht := extension f g hf hg he hp ht
  direct _ _ _ n r C h := direct n r C h
  relative _ _ _ _ _ _ n r P h := deRham n r P h

end mClaims

end
end SharpPeriods.SpecializationImage
