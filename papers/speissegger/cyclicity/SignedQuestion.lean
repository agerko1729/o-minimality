module
public import BoundQuestion

/-!
# Singular line fields after choosing finitely many weighted generators

A zero generator contributes no direction. At a common zero the line
field is singular. Regular periodic images are defined without signs.
Coherence asks for one choice of signs on a single sphere. It imposes
no regularity in the parameter, and gives no information about cycles.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Cyclicity
open Question FamilyQuestion CycleQuestion
set_option autoImplicit false

variable {A : Type} {m : ℕ}

def sign (s : Fin m → Bool) (i : Fin m) : ℝ := if s i then 1 else -1

def signed (G : Fin m → A × Space → Space) (s : Fin m → Bool) (w : A × Space) :=
  ∑ i, sign s i • G i w

/-- At each point the signed active generators lie on a common ray. -/
def Coherent (G : Fin m → A × Space → Space) (a : A) (s : Fin m → Bool) : Prop :=
  ∀ p ∈ sphere, ∃ (v : Space) (c : Fin m → ℝ),
    (∀ i, 0 ≤ c i) ∧ ∀ i, G i (a,p) = (sign s i * c i) • v

/-- A circuit with continuous nonvanishing velocity on its image.
Only the velocity along that image must lie in the local direction. -/
def LineOrbit (G : Fin m → A × Space → Space) (a : A) (C : Set Space) : Prop :=
  ∃ X : Space → Space, Orbit sphere X C ∧ ContinuousOn X C ∧
    ∀ p ∈ C, X p ≠ 0 ∧ ∃ (i : Fin m) (t : ℝ), X p = t • G i (a,p)

def LineCycle (G : Fin m → A × Space → Space) (a : A) (C : Set Space) : Prop :=
  LineOrbit G a C ∧ ∃ U : Set Space, IsOpen U ∧ C ⊆ U ∧
    ∀ C', LineOrbit G a C' → C' ⊆ U → C' = C

/-- Conditional reduction for finitely many generators. The construction
of these generators from analytic patches and the existence of coherent
signs on each sphere are proved separately in LineProof. -/
def SignedFiniteness : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set A) (m : ℕ) (G : Fin m → A × Space → Space),
    (∀ s, Given restrictedField (graph (univ ×ˢ sphere) (signed G s)) ∧
      Spherical (univ ×ˢ sphere) (signed G s)) →
    (∀ a ∈ K, ∃ s, Coherent G a s) →
    ∃ N : ℕ, ∀ a ∈ K, {C | LineCycle G a C}.encard ≤ N

end Speissegger.Cyclicity
