module

public import PeriodAnalyticDR.Resolution

@[expose] public section

/-!
# Analytic comparison on a smooth algebraic stratum
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.AnalyticDR

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeSheaf
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

attribute [local instance] HasDerivedCategory.standard
variable (F) (d : ℤ) {B : Sheaves X}

/-- Results for the given algebraic bundle and flat connection. -/
structure Conclusions (F : Connection M) : Prop where
  leading : Nonempty ((complex F).homology 0 ≅ (HodgeSheaf.solutions F).sheaf)
  vanish : ∀ i : ℤ, i ≠ 0 → (complex F).ExactAt i
  resolution : ∀ j : ℤ, Nonempty (Realizes F (HodgeSheaf.solutions F).sheaf j)
  sheaf : ∀ j : ℤ, ∀ W : Sheaves X, Nonempty (Realizes F W j) ↔
    Nonempty (W ≅ (HodgeSheaf.solutions F).sheaf)
  comparison : ∀ j : ℤ, ∀ (V : Points X → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (A : Rule V) (a : A.System),
    (Nonempty (Realizes F A.sheaf j) ↔ Nonempty (Comparison A.atPoint F)) ∧
    ∀ C : Comparison A.atPoint F, comparison F a (fromComparison F j C) = C
  stalks : ∀ (W : Sheaves X) (j : ℤ), Realizes F W j → Nonempty (Comparison (Stalks.rule W).atPoint F)
  algebraic : ∀ x (a : TangentProbe F x) (U : Op X) (_ : x ∈ Op.locus U) (ω : Op.sections U M) v δ,
    Tangent U a.p a.z v δ →
    a.covariant (sectionValue ω) v = sectionValue ((F.affine U).apply δ ω) x (a.g x)

theorem conclusions : Conclusions F where
  leading := ⟨homology F⟩
  vanish := exact_ne F
  resolution j := ⟨resolution F j⟩
  sheaf := realizes_iff F
  comparison j _ _ _ _ a := ⟨comparable_iff F j a, comparison_recovers F j a⟩
  stalks _ _ e := ⟨onStalks F e⟩
  algebraic _ a U h ω _ _ k := a.algebraic U h ω k

structure Claims : Prop where
  primitive : ∀ (E H : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (k : ℕ) (x : E) (ω : E → Poincare.Alt E H (k+1)),
    AnalyticAt ℂ ω x → extDeriv ω =ᶠ[𝓝 x] 0 →
    ∃ g : E → Poincare.Alt E H k, AnalyticAt ℂ g x ∧ extDeriv g =ᶠ[𝓝 x] ω
  stratum : ∀ (X : Schemes.Space) (M : X.left.Modules)
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (F : Connection M), Conclusions F

theorem verified : Claims where
  primitive _ _ _ _ _ _ _ _ _ _ := Poincare.primitive
  stratum _ _ _ _ _ F := conclusions F

end SharpPeriods.AnalyticDR
