module

public import PeriodRelativeBettiExact.Dual
public import PeriodRelativeBetti.Singular

@[expose] public section

/-!
# Identifying absolute singular chains with those of an empty-marked pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open Cycles.Transport (singularPair singularPairs)
variable (K : Type) [CommRing K] (B : TopPair.{0})

abbrev coeff := ModuleCat.of K K
abbrev absolute := (singularChainComplexFunctor (Mod K)).obj (coeff K)
abbrev original : ShortComplex (Chains K) := (singularPair B).chainComplexShortComplex (coeff K)
abbrev project : (absolute K).obj B.right ⟶ (chainFunctor K).obj B := (original K B).g
theorem exact_original : (original K B).ShortExact := (singularPair B).shortExact_chainComplexShortComplex (coeff K)

theorem project_natural {P Q : TopPair.{0}} (f : P ⟶ Q) :
    (absolute K).map f.hom.right ≫ project K Q = project K P ≫ (chainFunctor K).map f :=
  ((SSetPair.chainComplexFunctorπ (Mod K)).app (coeff K)).naturality (singularPairs.map f)

variable [IsEmpty B.left]

theorem empty_left : (original K B).f = 0 := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply SSet.chainComplex_hom_ext
  intro x
  exact isEmptyElim (Cycles.Chains.simplexEquiv B.left i x (.single 0))

instance : IsIso (project K B) := by
  have h := exact_original K B
  let _ : Epi (project K B) := h.epi_g
  let _ : Mono (project K B) := h.exact.mono_g (empty_left K B)
  exact isIso_of_mono_of_epi _

def absIso := asIso (project K B)

end SharpPeriods.RelativeBetti.LongExact
