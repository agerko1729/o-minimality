module

public import PeriodAlgebraicBundleNode.Comparison

@[expose] public section

/-! # Arithmeticity of ordinary affine Gauss–Manin classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleNode

open AlgebraicBundleGrowth AlgebraicBundlePush AlgebraicBundleResidue AlgebraicBundleForms
open Horizontal.Principal Descent

structure Claims : Prop where
  projection : ∀ (K M N : Type) [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (n k : ℕ) (P : Weyl K (n+k) M) (Q : Weyl K n N) (f : M →ₗ[K] N),
    Projection Q k P f → Regular P → Regular Q
  origin : ∀ (K F L R N : Type) [Field K] [CharZero K] [Field F] [Field L] [Algebra F L] [Algebra K L]
    [CommRing R] [Algebra K R] [Algebra L R] [IsScalarTower K L R] [Module.Finite F L] [Algebra.IsSeparable F L]
    [AddCommGroup N] [Module L N] (n : ℕ) (Q : Coframe.Coordinates K L (Fin n))
    (P : Spread.Smooth L R) (o : P.logarithmic = ∅) (D : Lattice.Calculus L (Fin n))
    (B : Descent.Connection D N), Coefficient.Dense (K := K) (F := F) Q.x → Readout (Q.absolute P o) B →
    ∃ (C : AlgebraicBundlePush.Complex K n) (g : WeylKatz.Map B C.op (algebraMap K L) Q.x),
      Regular C.op ∧ g.Generates
  arithmetic : ∀ (L R N : Type) [Field L] [Algebra ℂ L] (n d r : ℕ) [Algebra (FunctionField n) L]
    [CommRing R] [Algebra ℂ R] [Algebra L R] [IsScalarTower ℂ L R] [AddCommGroup N] [Module L N]
    (Q : Coframe.Coordinates ℂ L (Fin n)) (P : Spread.Smooth L R) (o : P.logarithmic = ∅)
    (D : Lattice.Calculus L (Fin n)) (B : Descent.Connection D N),
    Q.x = WeylKatz.position → (∀ c, algebraMap ℂ L c = algebraMap (FunctionField n) L (coefficients c)) →
    Descent.Basis (FunctionField n) L d → Readout (Q.absolute P o) B → Extends D ordinary →
    ∀ E : Descent.Basis L N r, B.Arithmetic E

theorem verified : Claims where
  projection _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp := hp.regular
  origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q P o _ _ h f := origin Q h P o f
  arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q P o _ _ hx hs V f hD E := arithmetic Q hx hs V P o f hD E

end SharpPeriods.AlgebraicBundleNode
