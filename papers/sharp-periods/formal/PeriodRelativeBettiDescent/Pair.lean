module

public import PeriodRelativeBettiDescent.Iso
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

/-!
# Comparing integral singular homology for a map of actual topological pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set CategoryTheory Cycles.Transport

variable {P Q : TopPair.{0}} (f : P ⟶ Q)

def sequences :
    (singularPair P).chainComplexShortComplex Z ⟶ (singularPair Q).chainComplexShortComplex Z where
  τ₁ := IntegralChains.integralFunctor.map f.hom.left
  τ₂ := IntegralChains.integralFunctor.map f.hom.right
  τ₃ := SSetPair.chainComplexMap (singularPairs.map f) Z
  comm₁₂ := by
    change IntegralChains.integralFunctor.map f.hom.left ≫ IntegralChains.integralFunctor.map Q.hom =
      IntegralChains.integralFunctor.map P.hom ≫ IntegralChains.integralFunctor.map f.hom.right
    rw [← Functor.map_comp,← Functor.map_comp]
    exact IntegralChains.integralFunctor.congr_map f.hom.w
  comm₂₃ := ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app Z).naturality (singularPairs.map f)

theorem pair (hl : Preserves f.hom.left.hom) (hr : Preserves f.hom.right.hom) (n : ℕ) :
    IsIso ((integral n).map f) := by
  have h₁ : QuasiIso (sequences f).τ₁ :=
    ⟨fun k => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (hl k)⟩
  have h₂ : QuasiIso (sequences f).τ₂ :=
    ⟨fun k => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (hr k)⟩
  have h := HomologicalComplex.HomologySequence.quasiIso_τ₃ (sequences f)
    ((singularPair P).shortExact_chainComplexShortComplex Z)
    ((singularPair Q).shortExact_chainComplexShortComplex Z) h₁ h₂
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp h n)

end SharpPeriods.RelativeBetti.Descent
