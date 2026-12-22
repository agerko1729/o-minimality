module

public import Speissegger.FamilyQuestion
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Oriented limits of periodic circuits and of their subarcs

The parameters may vary arbitrarily from one circuit to the next.
A limiting field, if there is one, can vanish on the whole limit set.
A uniform change-of-speed theorem records the order lost by convergence
of the images alone.
-/

@[expose] public section
noncomputable section
open Set Filter
namespace Speissegger.LimitQuestion
open Question FamilyQuestion

set_option autoImplicit false

abbrev Path := ℝ → Space
abbrev I := Icc (0:ℝ) 1

/-- Two-sided convergence of sets in the Hausdorff sense. -/
def ImagesTend (C : ℕ → Set Space) (F : Set Space) :=
  ∀ ε > (0:ℝ), ∀ᶠ k in atTop,
    (∀ x ∈ C k, ∃ y ∈ F, dist x y < ε) ∧ (∀ y ∈ F, ∃ x ∈ C k, dist x y < ε)

def Reparametrizes (g : ℝ → ℝ) (s t : ℝ) :=
  ContinuousOn g I ∧ StrictMonoOn g I ∧ g 0 = s ∧ g 1 = t

def OrderedLimit (L : FirstOrder.Language) [L.Structure ℝ]
    (K : ℝ) (γ : ℕ → Path) (s t : ℕ → ℝ) :=
  ∃ (g : ℕ → ℝ → ℝ) (φ : ℕ → ℕ) (p : Path),
    (∀ k, Reparametrizes (g k) (s k) (t k) ∧
      ∀ x ∈ I, ∀ y ∈ I, dist (γ k (g k x)) (γ k (g k y)) ≤ K * dist x y) ∧
    StrictMono φ ∧ ContinuousOn p I ∧ MapsTo p I sphere ∧ Names L (graph I p) ∧
    TendstoUniformlyOn (fun k => γ (φ k) ∘ g (φ k)) p atTop I ∧
    ((∀ k, γ k (s k) = γ k (t k)) → p 0 = p 1) ∧
    (∀ F : Set Space, IsClosed F → ImagesTend (fun k => γ k '' Icc (s k) (t k)) F →
      F = p '' I ∧ Names L F)

variable {A : Type}

def OnCircuit (V : A × Space → Space) (D : Set (A × Space)) (a : A)
    (γ : Path) (s t : ℝ) :=
  ∃ T : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ T ∧ γ 0 = γ T ∧ (a,γ 0) ∈ D ∧
    Segment (fun z => V (a,z)) (fibre D a \ {γ 0}) sphere γ T

def CircuitLimits (L : FirstOrder.Language) [L.Structure ℝ]
    (V : A × Space → Space) (D : Set (A × Space)) :=
  ∃ K > (0:ℝ), ∀ (a : ℕ → A) (γ : ℕ → Path) (s t : ℕ → ℝ),
    (∀ k, OnCircuit V D (a k) (γ k) (s k) (t k)) → OrderedLimit L K γ s t

/-- The bound depends only on the jointly given family of fields. -/
def Limits (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Space → Space) D, Given restrictedField (graph D V) → Spherical D V →
    CircuitLimits L V D

def Conjecture : Prop :=
  ∃ (d : germs → ℝ) (P : Predicates), (∀ f, 0 < d f) ∧ (∀ k, predicates d k ⊆ P k) ∧
    OMinimal (language (functions d) P) ∧ Families (language (functions d) P) ∧
    Limits (language (functions d) P)

end Speissegger.LimitQuestion
