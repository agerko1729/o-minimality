module
public import BoundQuestion

/-!
# Global finiteness for jointly analytic singular line fields on the sphere

The domains of the generators are open near the parameter and phase
points where they are used. Only the values on the sphere matter.
On each sphere the multipliers must be continuous and nonzero on
the whole overlap, even at singularities.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.AnalyticLines
open Question CycleQuestion
set_option autoImplicit false

variable {k : ℕ} {ι : Type}

/-- Local tangent generators in a family over K. The chart hypothesis
is joint in the parameter and the phase coordinates. -/
structure Family (K : Set (Fin k → ℝ)) (ι : Type) where
  D : ι → Set ((Fin k → ℝ) × Space)
  V : ι → (Fin k → ℝ) × Space → Space
  domains : ∀ i, IsOpen (D i)
  cover : ∀ a ∈ K, ∀ p ∈ sphere, ∃ i, (a,p) ∈ D i
  tangent : ∀ a ∈ K, ∀ p ∈ sphere, ∀ i, (a,p) ∈ D i → dot p (V i (a,p)) = 0
  analytic : ∀ a ∈ K, ∀ p ∈ sphere, ∀ i, (a,p) ∈ D i →
    ∃ n ∈ sphere, p ≠ pole n ∧
      AnalyticAt ℝ (fun w : (Fin k → ℝ) × Plane => V i (w.1, fromChart n w.2))
        (a, intoChart n p)
  agree : ∀ a ∈ K, ∀ i j,
    ∃ f : {p : Space // p ∈ sphere} → ℝ, ContinuousOn f {p | (a,p.val) ∈ D i ∩ D j} ∧
      ∀ p, (a,p.val) ∈ D i ∩ D j → f p ≠ 0 ∧ V j (a,p.val) = f p • V i (a,p.val)

variable {K : Set (Fin k → ℝ)}

/-- A regular periodic image, without a choice of global orientation.
The velocity is continuous on the image and tangent to the line there. -/
def ClosedOrbit (L : Family K ι) (a : Fin k → ℝ) (C : Set Space) : Prop :=
  ∃ X : Space → Space, Orbit sphere X C ∧ ContinuousOn X C ∧
    ∀ p ∈ C, X p ≠ 0 ∧ ∃ i, (a,p) ∈ L.D i ∧ ∃ t : ℝ, X p = t • L.V i (a,p)

/-- Isolation compares entire periodic images of the same line field. -/
def Isolated (L : Family K ι) (a : Fin k → ℝ) (C : Set Space) : Prop :=
  ClosedOrbit L a C ∧ ∃ U : Set Space, IsOpen U ∧ C ⊆ U ∧
    ∀ C', ClosedOrbit L a C' → C' ⊆ U → C' = C

/-- One finite bound works on the whole compact parameter set. -/
def GlobalFiniteness : Prop :=
  ∀ (k : ℕ) (K : Set (Fin k → ℝ)) (ι : Type) (L : Family K ι),
    IsCompact K → ∃ N : ℕ, ∀ a ∈ K, {C | Isolated L a C}.encard ≤ N

end Speissegger.AnalyticLines
