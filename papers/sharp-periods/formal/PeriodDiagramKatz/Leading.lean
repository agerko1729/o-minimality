module

public import PeriodDiagramKatz.Node

@[expose] public section

/-!
# The Čech correction vanishes on the first nonzero level
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

open Cartan

variable {K J : Type} [Field K] [Fintype J] {I R : J → Type} [∀ j, Fintype (I j)]
  [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] {B : Index J} {n : ℕ} {D : Calculus K (Fin n)}
  {T : Data B (total (Fin n) I) R} (h : T.Absolute D)

def node (j : J) : Node D (I j) (R j) :=
  ⟨T.frame j,T.commute j,h.const j,h.lift j⟩

def Below {V : J → Type} [∀ j, Zero (V j)] (B : Index J) (k : ℕ) (w : ∀ j, V j) : Prop :=
  ∀ j, (B.degree j).val < k → w j = 0

theorem boundary {V : J → Type} [∀ j, AddCommGroup (V j)] (P : Cartan.Diagram B V)
    {k : ℕ} {w : ∀ j, V j} (hw : Below B k w) {j : J} (hj : (B.degree j).val ≤ k) :
    P.boundary w j = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  by_cases he : B.sign j b = 0
  · rw [he,zero_smul]
  · have ha := (B.lower j b he).2
    rw [hw b (by omega),map_zero,smul_zero]

variable {k : ℕ} {w : Cochains I R} (hw : Below B k w) {j : J} (hj : (B.degree j).val ≤ k)

include hw hj in
theorem differential_le : h.relative.d w j = (node h j).d (w j) := by
  change (node h j).d (w j) + signMap _ _ (h.adapted.rel.diagram.boundary w j) = _
  rw [boundary _ hw hj,map_zero,add_zero]

include hw hj in
theorem action_le (i : Fin n) : T.action i w j = (node h j).action.op i (w j) := by
  have he : Below B k (up (H := Fin n) w) := by
    intro b hb
    change embed (w b) = 0
    rw [hw b hb,map_zero]
  rw [h.adapted.action_eq]
  change (node h j).action.op i (w j) - signMap _ _ (first i (T.diagram.boundary (up w) j)) = _
  rw [boundary _ he hj,map_zero,map_zero,sub_zero]

def closed (k : ℕ) : Submodule K (Cochains I R) where
  carrier := {w | w ∈ h.groups.closed ∧ Below B k w}
  zero_mem' := ⟨h.groups.closed.zero_mem,fun _ _ => rfl⟩
  add_mem' hx hy := ⟨h.groups.closed.add_mem hx.1 hy.1,fun _ e => by rw [Pi.add_apply,hx.2 _ e,hy.2 _ e,add_zero]⟩
  smul_mem' a _ hx := ⟨h.groups.closed.smul_mem a hx.1,fun _ e => by rw [Pi.smul_apply,hx.2 _ e,smul_zero]⟩

theorem closed_le (x : closed h k) (hj : (B.degree j).val ≤ k) : x.val j ∈ (node h j).groups.closed := by
  refine ⟨x.property.1.1 j,?_⟩
  change (node h j).d (x.val j) = 0
  rw [← differential_le h x.property.2 hj,show h.relative.d x.val = 0 from x.property.1.2]
  rfl

theorem preserves (i : Fin n) {x : Cochains I R} (hx : x ∈ closed h k) :
    T.action i x ∈ closed h k := by
  refine ⟨h.lifts.closed i hx.1,fun j hj => ?_⟩
  rw [action_le h hx.2 hj.le,hx.2 j hj,map_zero]

end SharpPeriods.DiagramKatz
