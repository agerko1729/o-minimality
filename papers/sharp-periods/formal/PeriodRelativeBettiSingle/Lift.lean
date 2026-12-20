module

public import PeriodRelativeBettiSingle.Shape
public import PeriodRelativeBettiResolve.Retarget

@[expose] public section

/-!
# Single-node homology and its ordinary singular representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open Set Cycles.Chains

variable (D : Diagram.System shape) (k : ℕ)

abbrev first := D.X (0 : Fin 1)

def target (i : shape.Node) : C(D.X i,first D) :=
  Fin.cases (ContinuousMap.id _) (fun j => j.elim0) i

theorem projectValue (x : D.Total) : Pair.project D (target D) k x = x k (0 : Fin 1) := by
  change (∑ i : Fin 1, mapping (target D i) k (x k i)) = _
  rw [Fin.sum_univ_one]
  exact mapping_id _

theorem diffValue (x : D.Total) : D.diff x k (0 : Fin 1) = boundary _ k (x (k+1) (0 : Fin 1)) := by
  rw [D.diff_apply,Pi.add_apply,D.horiz_apply,D.vert_apply]
  rw [Finset.sum_eq_zero (fun i _ => ?_),add_zero]
  · exact one_smul _ _
  rw [D.edge_zero (by change 0 ≠ 1;omega)]
  rfl

def put (z : Chain (first D) k) : D.Total := fun n => Pi.single (0 : Fin 1) (here k z n)

theorem put_grade (z : Chain (first D) k) : put D k z ∈ D.grade k := by
  intro n i h
  have e : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst i
  change n+0 ≠ k at h
  exact (Pi.single_eq_same _ _).trans (here_grade k z n (by omega))

@[simp] theorem put_value (z : Chain (first D) k) : put D k z k (0 : Fin 1) = z :=
  (Pi.single_eq_same _ _).trans (here_apply k z)

theorem ext {x y : D.Total} (hx : x ∈ D.grade k) (hy : y ∈ D.grade k)
    (h : x k (0 : Fin 1) = y k (0 : Fin 1)) : x = y := by
  funext n i
  have e : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst i
  by_cases he : n = k
  · subst n;exact h
  exact (hx n _ he).trans (hy n _ he).symm

theorem support_empty {X : TopCat.{0}} {z : Chain X k} (h : z ∈ supports (within ∅ k)) : z = 0 := by
  apply Finsupp.support_eq_empty.mp
  exact Finset.eq_empty_iff_forall_notMem.mpr fun σ hσ => h hσ (center k)

theorem put_cycle (z : Chain (first D) k) (h : IsCycle ∅ k z) : put D k z ∈ D.cycles k := by
  refine ⟨put_grade D k z,?_⟩
  cases k with
  | zero => exact D.degree_zero (put_grade D 0 z)
  | succ k =>
    refine ext D k (D.diff_grade (put_grade D _ z)) (Submodule.zero_mem _) ?_
    rw [diffValue,put_value]
    exact support_empty k h

def lift (z : Chain (first D) k) (h : IsCycle ∅ k z) : D.cycles k := ⟨put D k z,put_cycle D k z h⟩

end SharpPeriods.Hyperdescent.Single
