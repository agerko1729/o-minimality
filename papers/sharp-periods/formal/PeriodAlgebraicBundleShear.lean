module

public import PeriodAlgebraicBundleShear.Graph

@[expose] public section

/-! # Polynomial graph modules and integral Frobenius relations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleShear

open AlgebraicBundleGrowth SpecializationCenter

structure Claims : Prop where
  power : ∀ (R : Type) [Ring R] (p : ℕ), p.Prime → (p:R)=0 → ∀ D Y U : R,
    Conjugate.bracket D U = Y → Commute Y U → Commute (D^p) U → (D+Y)^p = D^p + Y^p
  dependent : ∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ) (P : Weyl K n M),
    Criterion P → ∀ (w : Fin (n+1) → ℕ) (v : Fin (n+1) → MvPolynomial (Symbol n) K),
      (∀ i, MvPolynomial.IsWeightedHomogeneous weight (v i) (w i)) →
      ∃ (q : MvPolynomial (Fin (n+1)) K) (k : ℕ),
        q ≠ 0 ∧ MvPolynomial.IsWeightedHomogeneous w q k ∧ MvPolynomial.aeval v q ∈ ideal P
  change : ∀ (K M ι : Type) [Field K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K n M) (e : ι → Symbol n) (S : Shear P e),
      (Criterion P → Criterion S.weyl) ∧ (P.Holonomic → S.weyl.Holonomic)
  graph : ∀ (K U V : Type) [Field K] [Fintype U] (n : ℕ) (G : Graph K n U V),
    Criterion G.module' ∧ G.module'.Holonomic

theorem verified : Claims where
  power _ _ _ := Conjugate.power
  dependent _ _ _ _ _ _ _ h _ _ := h.dependent
  change _ _ _ _ _ _ _ _ _ S := ⟨S.criterion,S.holonomic⟩
  graph _ _ _ _ _ _ G := ⟨G.criterion,G.holonomic⟩


end SharpPeriods.AlgebraicBundleShear
