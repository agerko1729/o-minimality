module

public import Speissegger.QuestionLeaves

/-!
# The sign decomposition of the 2022 progression construction

Each allowed cell is viewed in a stereographic chart. Neither component
of the velocity changes sign there. Curves may be parametrized at an
arbitrary continuous positive multiple of the prescribed velocity.
No embedding, finite frontier or endpoint convergence is assumed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


def fixedSign (H : Set Space) (f : Space → ℝ) : Prop :=
  (∀ p ∈ H, 0 ≤ f p) ∨ (∀ p ∈ H, f p ≤ 0)

def signCell (X : Space → Space) (H : Set Space) : Prop :=
  ∃ n ∈ sphere, (∀ p ∈ H, p ≠ pole n) ∧
    fixedSign H (fun p => (chartVelocity n X (intoChart n p)).1) ∧
    fixedSign H (fun p => (chartVelocity n X (intoChart n p)).2)

def oriented (X : Space → Space) (H : Set Space) (I : Set ℝ) (γ : ℝ → Space) : Prop :=
  ∃ s : ℝ → ℝ, ContinuousOn s I ∧ ∀ t ∈ I,
    0 < s t ∧ HasDerivAt γ (s t • X (γ t)) t ∧ X (γ t) ≠ 0 ∧ γ t ∈ H

def nextOriented (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (x y : Space) : Prop :=
  x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ X x ≠ 0 ∧ X y ≠ 0 ∧
  ∃ H ∈ C, ∃ (a b : Option ℝ) (γ : ℝ → Space),
    let I := times a b
    I.Nonempty ∧ oriented X H I γ ∧ MapClusterPt x (leftEnd a) γ ∧ y ∈ external (γ '' I)

def orientedGraph (X : Space → Space) (W : Set Space) (C : Set (Set Space)) : Set (Space × Space) :=
  {z | nextOriented X W C z.1 z.2 ∨ ((¬∃ y, nextOriented X W C z.1 y) ∧ z.2 = 0)}

def SignedEquivalence : Prop :=
  ∀ X W C, AnalyticField X → Sections W C → (∀ H ∈ C, signCell X H) →
    (∀ x y, nextOriented X W C x y ↔ next X W C x y) ∧
    orientedGraph X W C = forwardGraph X W C

end Speissegger.Question
