module

public import PeriodAlgebraicBundlePush.Complex
public import PeriodAlgebraicBundleGrowth

@[expose] public section

/-! # Holonomicity of relative de Rham cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush

open AlgebraicBundleGrowth

structure Claims : Prop where
  shift : ∀ (K : Type) [Field K] n (M : Type) [AddCommGroup M] [Module K M]
    (P : Weyl K n M) (V W : Tower K M) (L : Submodule K M), Good P V →
    (∀ k, W.F k ≤ L) → (∀ v ∈ L, ∃ k, v ∈ W.F k) → W.Acts P.action → ∃ d, ∀ k, V.F k ⊓ L ≤ W.F (d+k)
  exact : ∀ (K : Type) [Field K] [CharZero K] n (M N E : Type)
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup E] [Module K E]
    (P : Weyl K n M) (Q : Weyl K n N) (R : Weyl K n E) (f : M →ₗ[K] N) (g : N →ₗ[K] E),
    Linear P Q f → Linear Q R g → f.range = g.ker → P.Holonomic → R.Holonomic → Q.Holonomic
  sequence : ∀ (K : Type) [Field K] n (C : Complex K (n+1)),
    Injective C.into ∧ C.into.range = C.out.ker ∧ Surjective C.out
  projection : ∀ (K : Type) [Field K] [CharZero K] n r (C : Complex K (n+r)),
    C.op.Holonomic → (Complex.push n r C).op.Holonomic
  affine : ∀ (R M : Type) [CommRing R] [Algebra ℂ R] [Nontrivial R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M] [Module.Finite R M]
    (F : FormalConnection.Flat R M) (n r : ℕ) (u : Fin (n+r) → R) (d : Fin (n+r) → Derivation ℂ R R)
    (c : Variation.Coordinates u d), (Complex.deRham n r (Affine.action F c)).op.Holonomic

theorem verified : Claims where
  shift _ _ _ _ _ _ _ _ W L h := Graded.shift h L W
  exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := extension
  sequence _ _ _ C := ⟨C.into_injective,C.sequence,C.out_surjective⟩
  projection _ _ _ := Complex.direct
  affine _ _ _ _ _ _ _ _ _ _ _ F n r _ _ c := Complex.deRham_holonomic n r _ (Affine.holonomic F c)

end SharpPeriods.AlgebraicBundlePush
