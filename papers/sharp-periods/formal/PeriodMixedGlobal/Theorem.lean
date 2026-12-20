module

public import PeriodMixedComparison.Theorem
public import PeriodAnalyticComparison.Theorem
public import PeriodGeometricGlobal.Image

@[expose] public section

/-!
# The canonical algebraic realization with specified mixed Hodge data
-/

namespace SharpPeriods.MixedGlobal

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ)
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)

/-- A single isomorphism on the given stratum respects the left differential
operators, the specified filtrations and graded polarizations, the lattice,
and the original analytic and rational derived comparison maps. -/
def Carries (A : D.M ≅ (GeometricGlobal.image P d).M) :=
  let E := GeometricGlobal.image P d
  AlgebraicBundleRestriction.Matches E D A ∧ MixedComparison.Transfers D E B t A ∧
    AnalyticComparison.Compatible D E A ∧
    ∀ T : Bifiltered E.F depth, MixedComparison.Preserves B T A ↔ MixedComparison.flags B = MixedComparison.flags T

theorem canonical (h : RegularSingular D.F) :
    (GeometricGlobal.image P d).Graded ∧ ∃! A : D.M ≅ (GeometricGlobal.image P d).M, Carries D d B t A := by
  let E := GeometricGlobal.image P d
  obtain ⟨hg,A,ha,hu⟩ := MixedComparison.mixed D E B t h (GeometricGlobal.regular P d)
  exact ⟨hg,A,⟨(AlgebraicBundleRestriction.matches_iff E D A).mpr ha.1,ha,
    AnalyticComparison.compatible D E A ha.1,fun T => MixedComparison.strict_iff ha.1 B T⟩,
    fun X hx => hu X hx.2.1⟩

structure Claims : Prop where
  canonical : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (d : ℤ) {l : ℕ}
    {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B),
    RegularSingular D.F → (GeometricGlobal.image P d).Graded ∧
      ∃! A : D.M ≅ (GeometricGlobal.image P d).M, Carries D d B t A
  filtered : MixedComparison.Claims
  derived : AnalyticComparison.Claims

theorem verified : Claims := ⟨fun D d => canonical D d,MixedComparison.verified,AnalyticComparison.verified⟩

end
end SharpPeriods.MixedGlobal
