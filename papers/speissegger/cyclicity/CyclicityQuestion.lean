module
public import BoundQuestion

/-!
# Local finite cyclicity

Take K to be a singleton for the usual statement at a parameter.
H can be any compact phase set, in particular a limit periodic set.
The neighborhoods and the finite bound are all outputs.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Cyclicity
open Question FamilyQuestion CycleQuestion
set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Count whole orbits contained in W. Isolation is tested in the
original phase fiber, independently of the choice of W. -/
def LocalBound (K : Set A) (H : Set E) (D : Set (A × E)) (M : Set E) (V : A × E → E) : Prop :=
  ∃ (U : Set A) (W : Set E) (N : ℕ), IsOpen U ∧ IsOpen W ∧ K ⊆ U ∧ H ⊆ W ∧
    U ×ˢ W ⊆ D ∧ ∀ a ∈ U,
      {C | LimitCycle (M ∩ fibre D a) (fun p => V (a,p)) C ∧ C ⊆ W}.encard ≤ N

def PlaneCyclicity : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set A) (H : Set Plane) (D : Set (A × Plane)) (V : A × Plane → Plane),
    IsCompact K → IsCompact H → IsOpen D → K ×ˢ H ⊆ D →
    AnalyticOnNhd ℝ V (K ×ˢ H) → LocalBound K H D univ V

/-- Analyticity of the ambient velocity components is tested jointly
in the parameter and the two phase coordinates. Only values on the
sphere matter. The phase domain on the sphere is cut out by D. -/
def SphereCyclicity : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set A) (H : Set Space) (D : Set (A × Space)) (V : A × Space → Space),
    IsCompact K → IsCompact H → H ⊆ sphere → IsOpen D → K ×ˢ H ⊆ D →
    (∀ a ∈ K, ∀ p ∈ H, ∃ n ∈ sphere, p ≠ pole n ∧
      AnalyticAt ℝ (fun w : A × Plane => V (w.1, fromChart n w.2)) (a, intoChart n p)) →
    (∀ a p, p ∈ sphere → (a,p) ∈ D → dot p (V (a,p)) = 0) →
    LocalBound K H D sphere V

end Speissegger.Cyclicity
