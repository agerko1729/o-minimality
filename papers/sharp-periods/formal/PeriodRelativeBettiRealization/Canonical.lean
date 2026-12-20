module

public import PeriodRelativeBettiRealization.Realization
public import PeriodGeometricGlobal.Image

@[expose] public section

/-!
# The canonical regular left module and the pairing with relative cycles
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ)

/-- This regular realization is constructed from the scheme pair.
The pair need never be accompanied by a de Rham comparison. -/
def canonical : Realization P d :=
  (realizes (GeometricGlobal.image P d) (GeometricGlobal.shift P d) (GeometricGlobal.regular P d)).choose

theorem canonical_image : (canonical P d).image = GeometricGlobal.image P d :=
  (realizes (GeometricGlobal.image P d) (GeometricGlobal.shift P d) (GeometricGlobal.regular P d)).choose_spec

variable {P d}
namespace Realization
variable (A B : Realization P d)

theorem arithmetic : WeylKatz.Bundle.Global A.L.connection :=
  GeometricComparison.global A.image GeometricDirect.gaussManin A.regular

theorem rational : Rational A.L.connection :=
  IntegralTraits.rational _ A.arithmetic

def dual (x : Schemes.Point S) : P.cycles x ≃ₗ[ℂ] AlgebraicBundle.Dual A.M x := A.image.dual x

def period {U : S.left.Opens} (s : Γ(A.M,U)) (x : Schemes.Point S) (b : P.cycles x) : ℂ :=
  A.image.period s x b

theorem eval {U : S.left.Opens} (s : Γ(A.M,U)) (x : Schemes.Point S) (b : P.cycles x) :
    (A.dual x b).eval s = A.period s x b := A.image.eval s x b

theorem transports {x y : Schemes.Point S} (γ : Path x y) (w : ∀ t, P.cycles (γ t)) :
    Along A.L.connection γ (fun i => A.dual (γ i) (w i)) ↔ P.space.constant P.degree γ w :=
  A.image.transports γ w

theorem paths {x y : Schemes.Point S} (γ : Path x y) (u : P.cycles x) (v : P.cycles y) :
    P.Travels γ u v ↔ A.dual y v = parallel A.L.connection (.mk γ) (A.dual x u) :=
  A.image.travel_iff γ u v

/-- An isomorphism for the given left actions, preserving every
cycle evaluation in both directions. -/
def Matches (e : A.M ≅ B.M) : Prop :=
  (GeometricComparison.Matches B.image A.image e.hom ∧ GeometricComparison.Matches A.image B.image e.inv) ∧
    AlgebraicBundleAction.Isomorphism B.L A.L e

theorem matches_iff (e : A.M ≅ B.M) :
    Matches A B e ↔ GeometricComparison.IsComparison B.image A.image e := by
  have h (D : Realization P d) : AlgebraicBundleAction.lift D.L.connection = D.L :=
    AlgebraicBundleAction.unique (AlgebraicBundleAction.underlying _)
  refine Iff.trans ?_ (AlgebraicBundleRestriction.matches_iff B.image A.image e)
  unfold AlgebraicBundleRestriction.Matches
  change _ ↔ _ ∧ AlgebraicBundleAction.Isomorphism
    (AlgebraicBundleAction.lift B.L.connection) (AlgebraicBundleAction.lift A.L.connection) e
  rw [h,h]
  rfl

theorem unique : ∃! e : A.M ≅ B.M, Matches A B e := by
  simp only [matches_iff]
  exact GeometricComparison.unique B.image A.image B.rational A.regular

end Realization

end SharpPeriods.PerversePeriods
