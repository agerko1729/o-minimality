module

public import PeriodRelativeBettiStack.Shape
public import PeriodDiagram.Rates

@[expose] public section

/-!
# Projection of stacked chains onto the original diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open Cycles.Chains
open scoped Classical

variable {G : Diagram.Shape} {N : ℕ} (S : Diagram.System G) (T : Diagram.System (shape G N))
  (g : ∀ j, C(T.X j,S.X (slot G N j).1))

def get (n : ℕ) (j : (shape G N).Node) : T.Total →ₗ[ℂ] Chain (T.X j) n where
  toFun z := z n j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Push forward the degree-zero layer, with no reordering of
the simplex coordinates and no sign on the augmentation. -/
def project : T.Total →ₗ[ℂ] S.Total := LinearMap.pi fun k =>
  ∑ j, if (slot G N j).2 = 0 then (LinearMap.single ℂ (fun i => Chain (S.X i) k) (slot G N j).1).comp
    ((mapping (g j) k).comp (get T k j)) else 0

theorem project_apply (z : T.Total) (n : ℕ) :
    project S T g z n = ∑ j, if (slot G N j).2 = 0 then (Pi.single (slot G N j).1 (mapping (g j) n (z n j)) : S.Layer n) else 0 := by
  unfold project
  rw [LinearMap.pi_apply,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> rfl

/-- This identity needs no compatibility conditions on the
maps, and applies equally to continuous and to tame chains. -/
theorem project_eval {V : Type} [AddCommGroup V] [Module ℂ V] (z : T.Total) (n : ℕ)
    (A : ∀ i, Chain (S.X i) n →ₗ[ℂ] V) :
    (∑ i, A i (project S T g z n i)) =
      ∑ j, if (slot G N j).2 = 0 then A (slot G N j).1 (mapping (g j) n (z n j)) else 0 := by
  simp only [project_apply,Finset.sum_apply,map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> rename_i h
  · rw [Finset.sum_eq_single (slot G N j).1]
    · simp
    · intro i _ hi
      simp [hi]
    simp
  simp

theorem project_grade {k : ℕ} {z : T.Total} (h : z ∈ T.grade k) : project S T g z ∈ S.grade k := by
  intro n i he
  rw [project_apply,Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · rename_i hj
    by_cases hi : i = (slot G N j).1
    · have ht : n + (shape G N).level j ≠ k := by
        change n + (G.level (slot G N j).1 + (slot G N j).2) ≠ k
        rw [← hi,hj,add_zero]
        exact he
      simp only [h _ _ ht,map_zero,Pi.single_zero,Pi.zero_apply]
    exact Pi.single_eq_of_ne hi _
  rfl

/-- An augmentation computing the actual total Betti homology. -/
structure Computes (k : ℕ) : Prop where
  cycles : ∀ {z}, z ∈ T.cycles k → project S T g z ∈ S.cycles k
  bounds : ∀ {z}, z ∈ T.boundaries k → project S T g z ∈ S.boundaries k
  kernel : ∀ {z}, z ∈ T.cycles k → project S T g z ∈ S.boundaries k → z ∈ T.boundaries k
  onto : ∀ {v}, v ∈ S.cycles k → ∃ z ∈ T.cycles k, S.same k v (project S T g z)

end SharpPeriods.Hyperdescent.Stack
