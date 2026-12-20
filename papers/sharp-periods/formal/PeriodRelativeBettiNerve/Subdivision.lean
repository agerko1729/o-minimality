module

public import PeriodRelativeBettiNerve.Window

@[expose] public section

/-!
# Vertical subdivision and its natural chain homotopy
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Cycles.Chains

variable (X : TopCat.{0})

def subdivide : Map (singular X) (singular X) where
  toLinear := LinearMap.pi fun n => (refineChain X n).comp (LinearMap.proj n)
  graded {k z} h n e := by
    change refineChain X n (z n) = 0
    rw [h n e,map_zero]
  commutes x := funext fun n => boundary_refine (x (n+1))

def bounce : ∀ n, Chains X →ₗ[ℂ] Chain X n
  | 0 => 0
  | n+1 => (bridge X n).comp (LinearMap.proj n)

def prism : Chains X →ₗ[ℂ] Chains X := LinearMap.pi (bounce X)

theorem prism_grade {z : Chains X} {k} (h : z ∈ degree X k) : prism X z ∈ degree X (k+1) := by
  intro i e
  cases i with
  | zero => rfl
  | succ i =>
    change bridge X i (z i) = 0
    rw [h i (by omega),map_zero]

theorem prism_inside {z : Chains X} {U : Set X} (h : z ∈ inside U) : prism X z ∈ inside U := by
  intro i
  cases i with
  | zero => exact Submodule.zero_mem _
  | succ i => exact action_within (connecting i) (h i)

theorem prism_identity (z : Chains X) :
    differential X (prism X z) + prism X (differential X z) = z - subdivide X z := by
  funext i
  cases i with
  | zero =>
    change boundary X 0 (bridge X 0 (z 0)) + 0 = z 0 - refineChain X 0 (z 0)
    simp [bridge,connecting,refineChain,mesh,action_fundamental]
  | succ i =>
    change boundary X (i+1) (bridge X (i+1) (z (i+1))) + bridge X i (boundary X i (z (i+1))) =
      z (i+1) - refineChain X (i+1) (z (i+1))
    rw [bridge_boundary,sub_add_cancel]

variable {X} {Y : TopCat.{0}} (f : C(X,Y)) (z : Chains X)

theorem prism_natural : prism Y (send f z) = send f (prism X z) := by
  funext n
  cases n with
  | zero => exact (map_zero (mapping f 0)).symm
  | succ n => exact action_natural (connecting n) f (z n)

theorem subdivide_natural : subdivide Y (send f z) = send f (subdivide X z) :=
  funext fun n => action_natural (mesh n) f (z n)

end SharpPeriods.Hyperdescent
