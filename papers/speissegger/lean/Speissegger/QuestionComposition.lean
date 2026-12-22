module

public import Speissegger.QuestionOrientation

/-!
# Coordinate changes at a regular progression branch

The outgoing coordinate is inverted on its specified interval.
The branch condition excludes the default value of the geometric map.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


def coordinates (A : Space → Space) (ξ η : ℝ → Space) (b : ℝ) (f : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ ξ 0 ∧ AnalyticAt ℝ η 0 ∧ 0 < b ∧ InjOn η (Ioo 0 b) ∧
  Tendsto f (𝓝[>] 0) (𝓝[>] 0) ∧
  (∀ᶠ t in 𝓝[>] (0:ℝ), A (ξ t) ≠ 0 ∧ A (ξ t) ∈ η '' Ioo 0 b) ∧
  f =ᶠ[𝓝[>] 0] Function.invFunOn η (Ioo 0 b) ∘ A ∘ ξ

def Composed (f : ℝ → ℝ) : Prop :=
  ∃ X W C A ξ η b, AnalyticField X ∧ Sections W C ∧
    (graph univ A = forwardGraph X W C ∨ graph univ A = backwardGraph X W C) ∧
    coordinates A ξ η b f

def CompositionEquivalence : Prop :=
  (∀ f, Correspondence f ↔ Composed f) ∧
  ∀ X W C A ξ η b f, AnalyticField X → Sections W C →
    (graph univ A = leafGraph X W C ∨
      ((∀ H ∈ C, signCell X H) ∧ graph univ A = orientedGraph X W C)) →
    coordinates A ξ η b f → Correspondence f

end Speissegger.Question
