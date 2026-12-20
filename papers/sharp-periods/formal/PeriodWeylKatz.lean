module

public import PeriodWeylKatz.Bundle

@[expose] public section

/-!
# Periods of globally nilpotent differential modules on smooth strata
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth

open AlgebraicGeometry
open scoped AlgebraicGeometry Schemes

structure Claims : Prop where
  uniform : ∀ (n r d : ℕ) (L M K V : Type) [Field L] [AddCommGroup M] [Module L M]
    [Field K] [AddCommGroup V] [Module K V] [Algebra (FunctionField n) L]
    (D : Calculus L (Fin n)) (B : Connection D M) (E : Descent.Basis L M r)
    (P : Weyl K n V) (ρ : K →+* L) (u : Fin n → L) (f : Map B P ρ u)
    (_ : Descent.Basis (FunctionField n) L d), Extends D ordinary → Criterion P →
    Injective (MvPolynomial.eval₂Hom ρ u) → f.Generates →
    ∀ i, ∃ k : ℕ, ∀ v, Kills B E i (fun _ => k) v
  arithmetic : ∀ (n r d : ℕ) (L M : Type) [Field L] [Algebra (FunctionField n) L]
    [AddCommGroup M] [Module L M] (D : Calculus L (Fin n))
    (B : Connection D M) (E : Descent.Basis L M r) (_ : Descent.Basis (FunctionField n) L d),
    Extends D ordinary → Origin B → B.Arithmetic E
  scheme : ∀ {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : AlgebraicBundle.Connection M),
    Bundle.Global F → AlgebraicBundle.DefinableFrames F

theorem verified : Claims where
  uniform _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E _ _ _ f F h := f.uniform E F h
  arithmetic _ _ _ _ _ _ _ _ _ _ _ E F h := Origin.arithmetic E F h
  scheme := Bundle.Global.frames

end SharpPeriods.WeylKatz
