module

public import PeriodRelativeBettiMonodromy.Puncture

@[expose] public section

/-!
# Loops at every discrete valuation of an algebraic curve field
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Monodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods
open scoped AlgebraicGeometry Schemes Topology

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
  {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : CurveTest.Trait ℂ R L) (p : FieldPoint S L)

def Realized (V : CurveTest.Expansion T) (U : Op S) (h : p.center ∈ U.val) (c : ℝ) : Prop :=
  ∃ A : CurveTest.Arc (Op.ring U) c,
    (∀ r, CurveTest.DiscGerm.Rep (V.field (p.onRing U h r)) (fun z => A.point z r)) ∧
    ∀ (a : punctured c) (γ : Path a a), Bound P (γ.map (algebraic U A).continuous)

theorem places (V : CurveTest.Expansion T) (U : Op S) (h : p.center ∈ U.val) :
    ∀ᶠ c in atBot, Realized P T p V U h c := by
  filter_upwards [V.arcs (p.onRing U h)] with c hc
  obtain ⟨A,hA⟩ := hc
  exact ⟨A,hA,fun _ γ => arc P U A γ⟩

/-- The field-valued point need not extend to the DVR. -/
theorem place : ∃ (V : CurveTest.Expansion T) (U : Op S) (h : p.center ∈ U.val),
    ∀ᶠ c in atBot, Realized P T p V U h c := by
  obtain ⟨V⟩ := T.expansion
  obtain ⟨U,hU,_⟩ := Op.neighborhood ⊤ p.center trivial
  exact ⟨V,U,hU,places P T p V U hU⟩

end SharpPeriods.RelativeBetti.Monodromy
