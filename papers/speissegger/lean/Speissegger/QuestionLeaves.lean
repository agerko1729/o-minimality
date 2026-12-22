module

public import Speissegger.Question
public import Mathlib.Topology.ClusterPt

/-!
# The frontier convention for the progression on a spherical leaf

The external frontier of a leaf is its closure minus the leaf itself.
The incident leaf is oriented by the vector field. The inlet is required
only to be an accumulation point at the negative end. Any different
regular gate point on the external frontier is a candidate outlet.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question

set_option autoImplicit false

def times (a b : Option ℝ) : Set ℝ := a.elim univ Ioi ∩ b.elim univ Iio
def leftEnd (a : Option ℝ) : Filter ℝ := a.elim atBot fun t => 𝓝[>] t
def rightEnd (b : Option ℝ) : Filter ℝ := b.elim atTop fun t => 𝓝[<] t

def external {E : Type} [TopologicalSpace E] (L : Set E) : Set E := closure L \ L

def LeafProperty : Prop :=
  ∀ {E : Type} [MetricSpace E] (a b : Option ℝ) (γ : ℝ → E),
    let I := times a b
    I.Nonempty → IsEmbedding (I.domRestrict γ) → IsCompact (closure (γ '' I)) →
      (external (γ '' I)).Finite →
      ∃ p q, Tendsto γ (leftEnd a) (𝓝 p) ∧ Tendsto γ (rightEnd b) (𝓝 q) ∧
        external (γ '' I) = {p,q}

def nextLeaf (X : Space → Space) (W : Set Space) (C : Set (Set Space)) (x y : Space) : Prop :=
  x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ X x ≠ 0 ∧ X y ≠ 0 ∧
  ∃ H ∈ C, ∃ (a b : Option ℝ) (γ : ℝ → Space),
    let I := times a b
    I.Nonempty ∧
    (∀ t ∈ I, HasDerivAt γ (X (γ t)) t ∧ X (γ t) ≠ 0 ∧ γ t ∈ H) ∧
    IsEmbedding (I.domRestrict γ) ∧ (external (γ '' I)).Finite ∧
    MapClusterPt x (leftEnd a) γ ∧ y ∈ external (γ '' I)

def leafGraph (X : Space → Space) (W : Set Space) (C : Set (Set Space)) : Set (Space × Space) :=
  {z | nextLeaf X W C z.1 z.2 ∨ ((¬∃ y, nextLeaf X W C z.1 y) ∧ z.2 = 0)}

def LeafEquivalence : Prop :=
  LeafProperty ∧ ∀ X W C, AnalyticField X → Sections W C →
    (∀ x y, nextLeaf X W C x y ↔ next X W C x y) ∧ leafGraph X W C = forwardGraph X W C

end Speissegger.Question
