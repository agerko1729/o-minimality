module

public import PeriodDiagramKatz.Leading
public import PeriodDiagramKatz.Filtered

@[expose] public section

/-!
# The leading classes and the induced filtration of diagram cohomology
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

abbrev Level (B : Index J) (k : ℕ) := {j : J // (B.degree j).val = k}

variable (k : ℕ)

def classes : closed h k →ₗ[K] h.groups.Cohomology :=
  h.groups.quotient.comp (closed h k).subtype

def grade : closed h k →ₗ[K] (∀ j : Level B k, (node h j.val).groups.Cohomology) :=
  LinearMap.pi fun j => (node h j.val).groups.quotient.comp
    ((LinearMap.proj j.val).comp (closed h k).subtype)

def diagonal := pi fun j : Level B k => (node h j.val).connection

theorem simultaneous (i : Fin n) (x : closed h k) :
    ∃ y : closed h k, classes h k y = h.connection.op i (classes h k x) ∧
      grade h k y = (diagonal h k).op i (grade h k x) := by
  refine ⟨⟨_,preserves h i x.property⟩,(h.lifts.act_eq x.property.1 i).symm,funext ?_⟩
  intro j
  change (node h j.val).groups.quotient (T.action i x.val j.val) =
    (node h j.val).connection.op i ((node h j.val).groups.quotient (x.val j.val))
  rw [action_le h x.property.2 j.property.le,(node h j.val).rule (closed_le h x j.property.le)]

theorem stable : Stable h.connection (classes h k).range := by
  rintro i _ ⟨x,rfl⟩
  obtain ⟨y,hy,_⟩ := simultaneous h k i x
  exact ⟨y,hy⟩

/-- If all leading classes vanish, choose primitives on just these
nodes. Subtract their total coboundary to move up one level. -/
theorem advance (x : closed h k) (hx : grade h k x = 0) :
    classes h k x ∈ (classes h (k+1)).range := by
  have ht (j : J) : ∃ w : Form (I j) (R j), Skew w ∧
      ((B.degree j).val < k → w = 0) ∧ ((B.degree j).val = k → (node h j).d w = x.val j) := by
    by_cases hj : (B.degree j).val = k
    · have he := (node h j).groups.class_zero (closed_le h x hj.le)
      obtain ⟨v,hv,ev⟩ := he.mp (congrFun hx ⟨j,hj⟩)
      exact ⟨v,hv,by omega,fun _ => ev⟩
    · exact ⟨0,(forms _ _).zero_mem,fun _ => rfl,fun he => (hj he).elim⟩
  choose w hw hl he using ht
  have hv : h.relative.d w ∈ h.groups.exact := ⟨w,hw,rfl⟩
  have hh : x.val - h.relative.d w ∈ closed h (k+1) := by
    refine ⟨h.groups.closed.sub_mem x.property.1 (h.groups.le hv),fun j hj => ?_⟩
    rw [Pi.sub_apply,differential_le h hl (Nat.le_of_lt_succ hj)]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ht | ht
    · rw [hl j ht,x.property.2 j ht,map_zero,sub_zero]
    · rw [he j ht,sub_self]
  refine ⟨⟨_,hh⟩,?_⟩
  change h.groups.quotient (x.val - h.relative.d w) = h.groups.quotient x.val
  rw [map_sub,(h.groups.class_zero (h.groups.le hv)).mpr hv,sub_zero]

end SharpPeriods.DiagramKatz
