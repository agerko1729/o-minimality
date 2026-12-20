module

public import PeriodGeometricComparison.Regular
public import PeriodGeometricComparison.Unique

@[expose] public section

/-!
# Independence of the period language from the regular de Rham realization
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open GeometricPeriods GeometricDirect AlgebraicBundle SharpLN.Filtration SharpLN.LN
open scoped Schemes
variable (g : GaussManin)

include g in
theorem compare {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
    (D E : Image P) (hD : regular D) (hE : regular E) :
    ∃! A : E.M ≅ D.M, IsComparison D E A :=
  unique D E (rational D g hD) hE

/-- Choose one or several regular realizations over each family
that admits one. The choice may fix the cohomological shift. -/
structure Choice (C : Selection) : Prop where
  regular : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D : Image P}, C D → GeometricComparison.regular D
  complete : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {D : Image P},
    GeometricComparison.regular D → ∃ E : Image P, C E

variable {C : Selection} (h : Choice C)

include h g in
theorem generators {n : ℕ} {X : Set (RealSpace n)} : Graph C n X ↔ Graph regular n X := by
  constructor
  · intro q
    cases q with
    | stratum D hD ha hb => exact Graph.stratum D (h.regular hD) ha hb
  intro q
  cases q with
  | stratum D hD ha hb =>
    obtain ⟨E,hE⟩ := h.complete hD
    obtain ⟨m,hm,_⟩ := compare g D E hD (h.regular hE)
    exact Graph.stratum E hE (hm.equivalent.mpr ha) hb

include h g in
theorem language : strata C = strata regular := by
  funext n X F d
  exact propext (and_congr_right fun _ => and_congr_right fun _ => generators g h)

end SharpPeriods.GeometricComparison
