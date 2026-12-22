module

public import Speissegger.Question

/-!
# The obstruction to arbitrary first hits of different sections

The two sections are fixed. The coefficient and the starting coordinate
are both ε. The formula imposes no bound on the number of intervening
circuits, but confines the entire trajectory to an arbitrarily thin
neighborhood of the circle.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.Boundary
open Question

set_option autoImplicit false

/-- A family of affine planar fields with polynomial dependence on ε. -/
def velocity (ε : ℝ) (z : Plane) : Plane :=
  (ε^2 * (z.1-ε)-z.2,z.1-ε+ε^2*z.2)

def inlet (h : ℝ) : Plane := (1+h,0)
def outlet (k : ℝ) : Plane := (-1-k,0)

def tube (r : ℝ) : Set Plane :=
  {z | ∃ x y : ℝ, x^2+y^2=1 ∧ |z.1-x| < r ∧ |z.2-y| < r}

def hits (δ r : ℝ) : Set (ℝ × ℝ) :=
  {w | w.1 ∈ Ioo 0 δ ∧ w.2 ∈ Ioo 0 δ ∧ ∃ T > (0:ℝ), ∃ γ : ℝ → Plane,
    (∀ t ∈ Icc 0 T, HasDerivAt γ (velocity w.1 (γ t)) t) ∧
    (∀ t ∈ Icc 0 T, velocity w.1 (γ t) ≠ 0 ∧ γ t ∈ tube r) ∧
    γ 0 = inlet w.1 ∧ γ T = outlet w.2 ∧ ∀ t ∈ Ioo 0 T, γ t ∉ outlet '' Ioo 0 δ}

/-- Squaring is definable in any expansion of the real field.
No logarithm or sine symbol is assumed. -/
def Obstruction : Prop :=
  ∀ (L : FirstOrder.Language.{0,0}) [L.Structure ℝ], OMinimal L →
    (univ : Set ℝ).DefinableFun L (fun v : Fin 1 → ℝ => (v 0)^2) →
    ∀ δ > (0:ℝ), ∀ r > (0:ℝ), ¬ (univ : Set ℝ).Definable₂ L (hits δ r)

end Speissegger.Boundary
