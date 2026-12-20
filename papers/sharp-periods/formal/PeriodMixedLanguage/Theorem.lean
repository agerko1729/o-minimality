module

public import PeriodMixedLanguage.Graphs

@[expose] public section

/-!
# Theorem 1.1 with intrinsic smooth periods and arbitrary marked mixed realizations
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open SharpLN.LN GeometricPeriods PerversePeriods

structure Claims : Prop where
  recovery : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
    (T : MixedFlags.System P l k) (A B : Realization P d),
      MixedFlags.Accepted T A ↔ ∃ Y,extract B Y = T
  absolute : ∀ n (X : Set (RealSpace n)),Absolute n X ↔ GeometricScalar.Graph GeometricProducts.selection n X
  independent : ∀ R : Mark,GeometricScalar.Graph (algebraic R) = GeometricScalar.Graph (betti R)
  arbitrary : ∀ R : Generators,Regular R → GeometricProducts.Conclusion (expansion R)
  mixed : ∀ R : Mark,GeometricProducts.Conclusion (periods R)

theorem verified : Claims where
  recovery := @characterization
  absolute _ _ := absolute
  independent := graphs
  arbitrary _ := intermediate
  mixed := estimates

end SharpPeriods.MixedLanguage
