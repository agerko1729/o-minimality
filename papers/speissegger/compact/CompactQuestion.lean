module
public import BoundQuestion

/-!
# Compact families of vector fields

The velocity is an ambient triple. Joint analyticity is tested at
each parameter and point of the sphere, in one stereographic chart
containing that point. Values off the sphere are immaterial.
The parameter set need not be definable.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.CompactFamily
open Question FamilyQuestion CycleQuestion
set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def JointAnalytic (K : Set A) (V : A × Space → Space) : Prop :=
  ∀ a ∈ K, ∀ p ∈ sphere, ∃ n ∈ sphere, p ≠ pole n ∧
    AnalyticAt ℝ (fun w : A × Plane => V (w.1, fromChart n w.2)) (a, intoChart n p)

def Tangent (K : Set A) (V : A × Space → Space) : Prop :=
  ∀ a ∈ K, ∀ p ∈ sphere, dot p (V (a,p)) = 0

/-- One finite bound on the number of distinct isolated periodic orbit
images, with isolation tested against all periodic orbits on the sphere. -/
def SphereBound (K : Set A) (V : A × Space → Space) : Prop :=
  ∃ N : ℕ, ∀ a ∈ K,
    {C | LimitCycle sphere (fun p => V (a,p)) C}.encard ≤ N

def GlobalFiniteness : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set A) (V : A × Space → Space),
    IsCompact K → JointAnalytic K V → Tangent K V → SphereBound K V

def AmbientFiniteness : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set A) (V : A × Space → Space),
    IsCompact K → AnalyticOnNhd ℝ V (K ×ˢ sphere) → Tangent K V → SphereBound K V

/-- In the plane only orbits wholly contained in the specified compact
phase set are counted. Isolation is tested in the open phase domain. -/
def PlanarFiniteness : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set A) (H : Set Plane) (D : A → Set Plane) (V : A × Plane → Plane),
    IsCompact K → IsCompact H → (∀ a ∈ K, IsOpen (D a)) →
    AnalyticOnNhd ℝ V (K ×ˢ H) →
    ∃ N : ℕ, ∀ a ∈ K,
      {C | LimitCycle (D a) (fun p => V (a,p)) C ∧ C ⊆ H}.encard ≤ N

end Speissegger.CompactFamily
