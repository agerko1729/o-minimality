module

public import PeriodSchemePeriods.Pullback
public import PeriodSchemePeriods.TruePaths
public import PeriodSchemePeriods.Atoms

@[expose] public section

/-!
# Parameterized algebraic periods of scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles SharpLN.Filtration

/-- Intrinsic evaluation on a relative finite intersection diagram
computed using actual singular homology of the scheme fiber. -/
structure IntrinsicEvaluation : Prop where
  unique : ∀ {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} (A : Regions C f)
    {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    (p : X ⟶ affine K) (E : AffineRings.Layout (A.covering p).cochains)
    {k : ℕ} (z : A.Cohomology p k) (s : Point (affine K)), ∃! v, A.Integrates p E z s v
  pullback : ∀ {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {X Y : Space} (p : X ⟶ affine K) (f : Y ⟶ X) {C : Cover X m} (u : K →ₐ[ℂ] L)
    [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L] [Nontrivial K] [Nontrivial L]
    (A : Regions C f) (B : Regions (Pulled.cover p C u) (pullMap p (specMap u) f))
    (E : AffineRings.Layout (A.covering p).cochains) (F : AffineRings.Layout (B.covering (pr₂ p (specMap u))).cochains)
    {k : ℕ} (z : A.Cohomology p k) (s : Point (affine L)) (c : betti (pr₂ p (specMap u)) (pullMap p (specMap u) f) s k),
      B.period (pr₂ p (specMap u)) F ((Pulled.morphism p f C u).change A B z) s c =
        A.period p E z (along (specMap u) s) (rebase p f k (specMap u) s c)
  continuation : ∀ {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} {A : Regions C f}
    {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {p : X ⟶ affine K} {E : AffineRings.Layout (A.covering p).cochains}
    {k b l r : ℕ} {z : A.Cohomology p k} (P : Parameterized p A E z b l r),
      A.Continued p E z (show Used E.base P.domain from P.used) P.label P.scalar

theorem intrinsic_verified : IntrinsicEvaluation :=
  ⟨@Regions.unique,@Pulled.period,@Parameterized.intrinsic⟩

structure IntrinsicClaims : Prop where
  evaluation : IntrinsicEvaluation
  covers : ∀ (J : ℕ → ℕ) {L : Assignment}, Converse.Integrals L → Converse.Included (Generated J) L
  exact : Cycles.Conclusion Admits periodFormat

theorem scheme_periods_verified : IntrinsicClaims := ⟨intrinsic_verified,@included,sharp⟩
end SharpPeriods.Schemes
