module

public import PeriodRelativeBettiStack.Natural

@[expose] public section

/-!
# Augmentations of weighted diagrams as chain maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open Cycles.Chains
open scoped Classical
variable {G : Diagram.Shape} {N : ℕ} (S : Diagram.System G) (T : Diagram.System (shape G N))
  (g : ∀ j, C(T.X j,S.X (slot G N j).1))

abbrev put (n : ℕ) (i : G.Node) : Chain (S.X i) n →ₗ[ℂ] S.Layer n :=
  LinearMap.single ℂ (fun j => Chain (S.X j) n) i

theorem put_eq (n : ℕ) (i : G.Node) (v : Chain (S.X i) n) :
    put S n i v = Pi.single i v := rfl

theorem vert_put (n : ℕ) (i : G.Node) (v : Chain (S.X i) (n+1)) :
    S.vert n (put S (n+1) i v) = put S n i (G.sign i • boundary _ n v) := by
  funext j
  rw [Diagram.System.vert_apply,put_eq,put_eq]
  by_cases he : j = i
  · subst j; simp
  simp [he]

theorem horiz_put (n : ℕ) (i : G.Node) (v : Chain (S.X i) n) :
    S.horiz n (put S n i v) = ∑ j, ∑ e, G.weight j i e • put S n j (mapping (S.map j i e) n v) := by
  funext j
  rw [Diagram.System.horiz_apply,put_eq,Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same,Diagram.System.edge_apply,Finset.sum_apply,Pi.smul_apply,put_eq]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [hr.symm]
    simp
  · intro r _ hr; simp [hr]
  simp

def place (n : ℕ) (j : (shape G N).Node) : Chain (T.X j) n →ₗ[ℂ] S.Layer n :=
  if (slot G N j).2 = 0 then (put S n (slot G N j).1).comp (mapping (g j) n) else 0

theorem projection (z : T.Total) (n : ℕ) : project S T g z n = ∑ j, place S T g n j (z n j) := by
  rw [project_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold place
  split <;> rfl

theorem place_vert (n : ℕ) (j : (shape G N).Node) (v : Chain (T.X j) (n+1)) :
    place S T g n j ((shape G N).sign j • boundary _ n v) = S.vert n (place S T g (n+1) j v) := by
  unfold place
  split
  · rename_i h
    have he : (shape G N).sign j = G.sign (slot G N j).1 := by
      change (-1)^(G.level _ + (slot G N j).2) = _
      rw [h,add_zero];rfl
    rw [LinearMap.comp_apply,LinearMap.comp_apply,vert_put,map_smul,he,boundary_mapping]
  simp

/-- Compatibility of formal horizontal arrows with augmentation.
Degree-one simplicial faces have equal image and opposite sign. -/
def Aligned := ∀ (j : (shape G N).Node) (V : Type) [AddCommGroup V] [Module ℂ V]
    (F : ∀ i, C(T.X j,S.X i) → V),
  (∑ t, ∑ e, if (slot G N t).2 = 0 then
    (shape G N).weight t j e • F (slot G N t).1 ((g t).comp (T.map t j e)) else 0) =
  if (slot G N j).2 = 0 then ∑ i, ∑ e, G.weight i (slot G N j).1 e •
    F i ((S.map i (slot G N j).1 e).comp (g j)) else 0

variable {S T g} (h : Aligned S T g)

include h in
theorem Aligned.place_horiz (n : ℕ) (j : (shape G N).Node) (v : Chain (T.X j) n) :
    (∑ t, place S T g n t (T.edge t j n v)) = S.horiz n (place S T g n j v) := by
  let F (i : G.Node) (f : C(T.X j,S.X i)) := put S n i (mapping f n v)
  refine Eq.trans ?_ ((h j (S.Layer n) F).trans ?_)
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Diagram.System.edge_apply,map_sum,map_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold place
    split
    · simp only [F,mapping_comp,LinearMap.comp_apply]
    simp
  unfold place
  split
  · simp only [LinearMap.comp_apply,horiz_put,F,mapping_comp]
  simp

include h in
theorem Aligned.diff (z : T.Total) : project S T g (T.diff z) = S.diff (project S T g z) := by
  funext n
  simp only [projection,Diagram.System.diff_apply,Pi.add_apply,Diagram.System.vert_apply,
    Diagram.System.horiz_apply,map_add,Finset.sum_add_distrib,map_sum,place_vert]
  rw [Finset.sum_comm]
  simp only [h.place_horiz]

end SharpPeriods.Hyperdescent.Stack
