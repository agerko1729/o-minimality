import SharpPfaffian.Extension.Sharp

/-!
# Costs of individual Rolle leaves in a single sharp filtration

The distributions are unoriented. We use local normal covectors and
implicit hypersurface charts. No common defining equation, transverse
coordinate or bound on the number of charts is part of the data.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

variable {n : ℕ}

/-- Graph of the vector membership relation, in point-then-vector coordinates. -/
def incidence (U : Set (RealSpace n)) (d : RealSpace n → Submodule ℝ (RealSpace n)) :
    Set (RealSpace (n+n)) :=
  {z | project (left n n) z ∈ U ∧ project (right n n) z ∈ d (project (left n n) z)}

/-- A local graph over the coordinates other than `i`. Its defining
function has derivative one in the omitted coordinate. -/
def discrepancy (i : Fin n) (g : RealSpace n → ℝ) (x : RealSpace n) :=
  x i - g (Function.update x i 0)

/-- An embedded, relatively closed integral hypersurface for a C¹ field.
For the path condition see Speissegger, The Pfaffian closure of an
o-minimal structure, Definition 1.1. The endpoints can coincide.
Maximality is redundant by local uniqueness and relative closedness,
as explained in the proof of Corollary 10.3. -/
structure IsLeaf (U : Set (RealSpace n)) (d : RealSpace n → Submodule ℝ (RealSpace n))
    (L : Set (RealSpace n)) : Prop where
  domain : IsOpen U
  subset : L ⊆ U
  closed : closure L ∩ U ⊆ L
  connected : IsConnected L
  normal : ∀ x ∈ U, ∃ r : RealSpace n → RealSpace n →L[ℝ] ℝ,
    ContDiffAt ℝ 1 r x ∧ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (r y).ker = d y
  chart : ∀ x ∈ L, ∃ (i : Fin n) (g : RealSpace n → ℝ),
    ContDiffAt ℝ 1 (discrepancy i g) x ∧
    ∀ᶠ y in 𝓝 x, (y ∈ L ↔ discrepancy i g y = 0) ∧
      (y ∈ L → (fderiv ℝ (discrepancy i g) y).ker = d y)
  rolle : ∀ (a b : ℝ) (u : ℝ → RealSpace n), a < b →
    (∀ s ∈ Icc a b, u s ∈ U ∧ ContDiffAt ℝ 1 u s) → u a ∈ L → u b ∈ L →
      ∃ s ∈ Icc a b, deriv u s ∈ d (u s)

/-- Closure under taking individual leaves. There is no parameter indexing
an arbitrary choice of leaf from each distribution in a family. -/
def Closed (B : Assignment) : Prop :=
  ∀ n (U : Set (RealSpace n)) d L, IsLeaf U d L →
    Expressible B U → Expressible B (incidence U d) → Expressible B L

/-- Start with sharp cells and trivial degree zero. The resulting filtration
retains all base costs and generates the least expansion closed under taking
leaves. The two inputs and the leaf are measured in this same filtration. -/
def LeafCosts : Prop :=
  ∀ (A : Assignment) (H : ℕ → ℕ), Sharp A A H → Primrec H →
    ∃ (B : Assignment) (J : ℕ → ℕ), Sharp B B J ∧ Primrec J ∧
      (∀ n X F D, Cost A n X F D → Cost B n X F D) ∧
      (∀ n (U : Set (RealSpace n)) d L F D, IsLeaf U d L → 0 < D →
        Cost B n U F D → Cost B (n+n) (incidence U d) F D →
          Cost B n L (F+1) D) ∧
      Closed B ∧ (∀ C, Conservative A C → Closed C → Conservative B C)

/-- Sharp base cell estimates suffice, even for an input filtration with
nonconstant sets of degree zero. All positive pairs are retained, and
every base set is still present. -/
def PositiveLeafCosts : Prop :=
  ∀ (A : Assignment) (H : ℕ → ℕ), Monotone H → Primrec H →
    (∀ n X F D, A n X F D → n ≤ F) → CellEstimate (Cost A) H H →
    ∃ (B : Assignment) (J : ℕ → ℕ), Sharp B B J ∧ Primrec J ∧
      (∀ n X F D, 0 < D → Cost A n X F D → Cost B n X F D) ∧ Conservative A B ∧
      (∀ n (U : Set (RealSpace n)) d L F D, IsLeaf U d L → 0 < D →
        Cost B n U F D → Cost B (n+n) (incidence U d) F D →
          Cost B n L (F+1) D) ∧
      Closed B ∧ (∀ C, Conservative A C → Closed C → Conservative B C)

end SharpLN.Rolle
