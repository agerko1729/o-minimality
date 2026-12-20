module

public import PeriodFiniteHodge.Results
public import PeriodRelativeBettiZero.Form
public import PeriodRelativeBettiZero.Path

@[expose] public section

/-!
# Hodge comparison for degree zero and for geometric systems of finite monodromy
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle HodgeBundles Hodge.Decomposition
open scoped Schemes AlgebraicGeometry

structure Claims : Prop where
  degreeZero : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (h : P.degree = 0),
    FiniteMonodromy P ∧ ∀ D : Image P, Conclusion D 0 (RelativeBetti.Zero.form P h)
  criterion : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S), FiniteMonodromy P ↔ Nonempty (Form P)
  small : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S),
    (∀ x, finrank ℂ (MixedComparison.V P x) ≤ 1) → FiniteMonodromy P
  finite : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S), FiniteMonodromy P →
    ∃ E : Form P, ∀ D : Image P, ∀ a, Conclusion D a E
  mixed : MixedStrictness.Claims

theorem verified : Claims where
  degreeZero := fun P h => ⟨RelativeBetti.Zero.finite P h,fun D => conclusion D 0 _⟩
  criterion := finite_iff
  small := small
  finite := fun _ => finite
  mixed := MixedStrictness.verified

end SharpPeriods.FiniteHodge
