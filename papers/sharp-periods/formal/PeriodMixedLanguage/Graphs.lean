module

public import PeriodMixedLanguage.Marked

@[expose] public section

/-!
# Equality of scalar generators for marked Betti and algebraic Hodge systems
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open AlgebraicBundle GeometricPeriods GeometricScalar PerversePeriods SharpLN.LN SharpLN.Filtration Converse
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {j : ℕ}

variable (R : Mark)

theorem graphs : GeometricScalar.Graph (algebraic R) = GeometricScalar.Graph (betti R) := by
  funext n X
  apply propext
  constructor
  · intro h
    cases h with
    | scalar D hD W a f hb =>
      obtain ⟨E,e,r,s⟩ := canonical R hD
      obtain ⟨m,hm,_⟩ := GeometricComparison.verified.comparison E D r s
      refine .scalar E e W (m.hom.app _ a) f fun x => ?_
      obtain ⟨b,hh⟩ := hb x
      exact ⟨b,fun y γ c hc => funext fun i =>
        (hm.1.1 _ a _ y.prop.1 c).trans (congrFun (hh y γ c hc) i)⟩
  intro h
  cases h with
  | scalar D hD W a f hb => exact .scalar D (convert R hD) W a f hb

/-- Use the sheaf of intrinsic de Rham classes for smooth affine
absolute families. On arbitrary pairs include the indicated mixed
realizations of the rational relative direct image. -/
abbrev periods := expansion (GeometricScalar.Graph (algebraic R))

theorem estimates : GeometricProducts.Conclusion (periods R) := by
  apply intermediate
  intro n X h
  cases h with
  | scalar D hD W a f hb => exact .scalar D (sharp_input R hD) W a f hb

end SharpPeriods.MixedLanguage
