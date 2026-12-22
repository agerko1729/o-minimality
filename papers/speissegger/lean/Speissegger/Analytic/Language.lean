module

public import Speissegger.Analytic.Passages

@[expose] public section

/-!
# A single first-order expansion for planar passages

The language contains restricted analytic functions, exponentiation
and the predicates definable from the common endpoint system.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Analytic

set_option autoImplicit false

abbrev realLanguage := Named.language ∅ (fun _ => 1) true (Named.allRelations sourceAtoms)

def NamesPassages (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Set A) (V : A × Plane → Plane),
    IsCompact B → Definable sourceAtoms B →
    AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1) →
    (∀ W H, Definable sourceAtoms W → Definable sourceAtoms H →
      W ⊆ B ×ˢ Metric.ball 0 1 → Recovery.within B H →
      (∀ a ∈ B, IsPreconnected (sliceAt W a)) →
      (∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) →
      Named.Names L (returns V W H) ∧ Named.Names L (markedReturns V W H)) ∧
    (∀ H Y, Definable sourceAtoms H → Definable sourceAtoms Y → Recovery.within B H →
      Named.Names L (hits B V H Y) ∧ Named.Names L (markedHits B V H Y)) ∧
    (∀ E bs, Definable sourceAtoms E → E ⊆ Prod.fst ⁻¹' B →
      (∀ b ∈ bs, b.Named sourceAtoms ∧ Boxed B b ∧ Itinerary.Suitable V E b) → bs ≠ [] →
      Named.Names L (Itinerary.graph V E bs) ∧
      ∀ Y, Definable sourceAtoms Y → Named.Names L (Itinerary.firstGraph V E bs Y))

theorem names_passages {D : Set (ℝ → ℝ)} {d : D → ℝ} :
    NamesPassages (Named.language D d true (Named.allRelations sourceAtoms)) := by
  intro A _ _ _ B V hB hb ha
  refine ⟨fun W H hw hh hsw hsh hc hd => ?_,fun H Y hH hY hs => ?_,fun E bs hE he h hn => ?_⟩
  · exact ⟨Named.names (analytic_returns hB hb ha hw hh hsw hsh hc hd),
      Named.names (analytic_marked_returns hB hb ha hw hh hsw hsh hc hd)⟩
  · obtain ⟨h₁,h₂⟩ := analytic_hits hB hb ha hH hY hs
    exact ⟨Named.names h₁,Named.names h₂⟩
  obtain ⟨_,h₁,h₂⟩ := analytic_itinerary hB hb ha hE he h hn
  exact ⟨Named.names h₁,fun Y hY => Named.names (h₂ Y hY)⟩

def LocalTransitions : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane),
    (∀ p ∈ Metric.closedBall (0 : Plane) 1, AnalyticAt ℝ V (a,p)) →
    ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) (Metric.ball 0 1) →
    V (a,γ 0) ≠ 0 → V (a,γ 1) ≠ 0 → Itinerary.Localized V a γ

theorem planar_analytic : Named.Minimal realLanguage ∧ NamesPassages realLanguage ∧
    Named.NamesReturns sourceAtoms realLanguage ∧ LocalTransitions := by
  have h : Interprets sourceAtoms realLanguage :=
    Named.interprets (D := ∅) (fun f => (show False from f.property).elim) (fun _ => Subset.rfl)
  exact ⟨fun _ _ hs => h.unary source_oMinimal hs,names_passages,Named.returns common_expansion,
    fun _ _ _ _ _ _ _ => analytic_localized⟩

end Speissegger.Analytic
