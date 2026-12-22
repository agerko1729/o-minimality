module

public import Speissegger.FamilyQuestion
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Maximal solutions of scalar initial-value problems

Parameters and both initial coordinates vary. Open phase domains can
vary with the parameter. The only regularity condition is on each phase
fibre. The first-order input formula describes the graph on the domain.

The statement uses ordinary two-sided derivatives throughout a closed,
possibly degenerate interval, in either orientation. A solution is
represented by a total real function with no equation required outside
the indicated interval.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.InitialValue
open Question FamilyQuestion

set_option autoImplicit false

def Solves (D : Set Plane) (f : Plane → ℝ) (u : ℝ → ℝ) (s : ℝ) : Prop :=
  (s,u s) ∈ D ∧ HasDerivAt u (f (s,u s)) s

def Reaches (D : Set Plane) (f : Plane → ℝ) (x y : Plane) : Prop :=
  ∃ u : ℝ → ℝ, u x.1 = x.2 ∧ u y.1 = y.2 ∧ ∀ s ∈ uIcc x.1 y.1, Solves D f u s

def endpoints {A : Type} (D : Set (A × Plane)) (f : A × Plane → ℝ) :
    Set (A × Plane × Plane) :=
  {w | Reaches (fibre D w.1) (fun z => f (w.1,z)) w.2.1 w.2.2}

def Regular {A : Type} (D : Set (A × Plane)) (f : A × Plane → ℝ) : Prop :=
  ∀ a, IsOpen (fibre D a) ∧ ContDiffOn ℝ 1 (fun z => f (a,z)) (fibre D a)

/-- The interval is the full domain of the endpoint relation. Every
solution through the initial point agrees there and has smaller or
equal domain. Uniqueness concerns the function on this interval only. -/
def Maximal (D : Set Plane) (f : Plane → ℝ) (x : Plane) : Prop :=
  ∃ (S : Set ℝ) (u : ℝ → ℝ), IsOpen S ∧ S.OrdConnected ∧ x.1 ∈ S ∧ u x.1 = x.2 ∧
    (∀ s ∈ S, Solves D f u s) ∧
    (∀ s t, Reaches D f x (s,t) ↔ s ∈ S ∧ u s = t) ∧
    ∀ (J : Set ℝ) (v : ℝ → ℝ), J.OrdConnected → x.1 ∈ J → v x.1 = x.2 →
      (∀ s ∈ J, Solves D f v s) → J ⊆ S ∧ EqOn v u J

def Families (L : FirstOrder.Language) [L.Structure ℝ] : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (f : A × Plane → ℝ) D, Given restrictedField (graph D f) → Regular D f →
      Names L (endpoints D f) ∧
      ∀ a x, x ∈ fibre D a → Maximal (fibre D a) (fun z => f (a,z)) x

end Speissegger.InitialValue
