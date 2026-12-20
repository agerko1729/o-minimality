module

public import PeriodRelativeBettiRealization.Derived
public import PeriodMixedComparison.Theorem
public import PeriodAnalyticComparison.Isomorphism

@[expose] public section

/-!
# Transport of the lattice, rational structure and specified mixed data
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard


open HodgeBundles
namespace Realization

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}
  {A B : Realization P d} {e : A.M ≅ B.M} (h : Corresponds A B e)

namespace Corresponds
include h

theorem identifies : GeometricComparison.IsComparison B.image A.image e :=
  (matches_iff A B e).mp ((corresponds_iff e).mp h)

theorem cycles (x : Schemes.Point S) (b : P.cycles x) :
    Map.dual e.hom x (B.dual x b) = A.dual x b := by
  refine RationalMorphism.dual_unique e.hom (fun U _ s => (Map.eval e.hom x s _).symm) ?_
  intro U hx s
  rw [B.eval,A.eval]
  exact h.identifies.1.1 U s x hx b

theorem coefficients (x : Schemes.Point S) :
    (Map.fiber e.hom x) ⁻¹' MixedComparison.integral B.image x = MixedComparison.integral A.image x ∧
    (Map.fiber e.hom x) ⁻¹' MixedComparison.rational B.image x = MixedComparison.rational A.image x :=
  ⟨MixedComparison.lattice h.identifies.1.1 x,MixedComparison.fraction h.identifies.1.1 x⟩

/-- The derived arrow here is represented by an isomorphism
of the actual analytic de Rham complexes. -/
def complexes : AnalyticDR.complex A.L.connection ≅ AnalyticDR.complex B.L.connection :=
  AnalyticComparison.chainIso e h.identifies.2.1 h.identifies.2.2

theorem square :
    A.comparison ≪≫ (shiftFunctor _ d).mapIso (DerivedCategory.Q.mapIso h.complexes) = B.comparison := by
  apply Iso.ext
  exact h.2.choose_spec

theorem mixed {l : ℕ} {depth : Fin l → ℕ} (F : Bifiltered A.image.F depth)
    (m : Hodge.Decomposition.Graded A.image.identify F) :
    MixedComparison.Transfers A.image B.image F m e := by
  obtain ⟨_,b,hb,_⟩ := MixedComparison.mixed A.image B.image F m A.regular B.regular
  have hb' := (matches_iff A B b).mpr hb.1
  have he : e = b := Iso.ext (h.2.unique hb'.commutes)
  rw [he]
  exact hb

theorem filtered {l : ℕ} {depth : Fin l → ℕ} (F : Bifiltered A.image.F depth) (G : Bifiltered B.image.F depth) :
    MixedComparison.Preserves F G e ↔ MixedComparison.flags F = MixedComparison.flags G :=
  MixedComparison.strict_iff h.identifies F G

end Corresponds
end Realization

end SharpPeriods.PerversePeriods
