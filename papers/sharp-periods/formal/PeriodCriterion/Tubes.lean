module

public import PeriodCriterion.Dynamics
public import SharpLN.ChartTubes

@[expose] public section

/-!
# Open support in the product of the box with the state space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Set MvPolynomial Filter

open scoped Topology
variable {n k : ℕ}

namespace Entry
variable (A : Entry n k)

def margin (z : RealSpace (n+k)) :=
  min (affineMin (fun i => X (left n k i) - C (A.lo i)) z)
    (min (affineMin (fun i => C (A.hi i) - X (left n k i)) z) (A.den z ^ 2))

def tube := {z | 0 < A.margin z}
def width := 2*n+(2*n+(1+(A.degree+A.degree)))
def format := max (n+k) A.level
def blockFormat := A.format+A.width

theorem levels : LevelCosts A.margin A.width := by
  apply LevelCosts.min
  · exact affineMin_levels fun i => (totalDegree_sub _ _).trans (by simp)
  apply LevelCosts.min
  · exact affineMin_levels fun i => (totalDegree_sub _ _).trans (by simp)
  have h := A.den_cost.sq
  exact ⟨(polynomial_smooth h).continuous,fun r => h.le (SmoothSA.BExpr.const r),
    fun r => (SmoothSA.BExpr.const r).le h⟩

theorem tube_iff (z : RealSpace (n+k)) :
    z ∈ A.tube ↔ project (left n k) z ∈ A.param.box ∧ A.den z ≠ 0 := by
  simp only [tube,margin,mem_ofPred_eq,lt_min_iff,affineMin_pos,eval_sub,eval_C,
    eval_X,sub_pos,sq_pos_iff]
  exact ⟨fun h => ⟨fun i => ⟨h.1 i,h.2.1 i⟩,h.2.2⟩,
    fun h => ⟨fun i => (h.1 i).1,fun i => (h.1 i).2,h.2⟩⟩

theorem in_tube : A.param.graph ⊆ A.tube := by
  rintro z ⟨x,hx,rfl⟩
  refine (A.tube_iff _).mpr ⟨?_,A.nonzero x hx⟩
  change project A.param.base (A.param.map x) ∈ A.param.box
  rwa [A.param.recover]

def reset := A.param.map ∘ project (left n k)
def defect (z : RealSpace (n+k)) := z - A.reset z

theorem reset_cont {z : RealSpace (n+k)} (hz : z ∈ A.tube) : ContinuousAt A.reset z :=
  (A.dynamics.smooth _ ((A.tube_iff z).mp hz).1).continuousAt.comp (continuous_project _).continuousAt

theorem exact_graph {z : RealSpace (n+k)} (hz : z ∈ A.tube) :
    z ∈ A.param.graph ↔ A.defect z = 0 := by
  rw [defect,sub_eq_zero]
  constructor
  · rintro ⟨x,_,rfl⟩
    change _ = A.param.map (project A.param.base (A.param.map x))
    rw [A.param.recover]
  · exact fun h => ⟨_,((A.tube_iff _).mp hz).1,h.symm⟩

theorem relatively_closed : A.param.graph = A.tube ∩ closure A.param.graph := by
  refine Subset.antisymm (fun _ hx => ⟨A.in_tube hx,subset_closure hx⟩) ?_
  rintro z ⟨hz,hc⟩
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hc
  have ht' : Tendsto (A.reset ∘ v) atTop (𝓝 z) := by
    rw [show A.reset ∘ v = v from funext fun i =>
      (sub_eq_zero.mp ((A.exact_graph (A.in_tube (hv i))).mp (hv i))).symm]
    exact ht
  exact (A.exact_graph hz).mpr (sub_eq_zero.mpr
    (tendsto_nhds_unique ht' ((A.reset_cont hz).tendsto.comp ht)))

end Entry

inductive ListBlocks (C : Family) : Blocks where
  | graph {n k : ℕ} (A : Entry n k) (h : C n k A) :
      ListBlocks C (n+k) A.tube A.param.graph A.blockFormat 1

inductive Graphs (C : Family) : Assignment where
  | graph {n k : ℕ} (A : Entry n k) (h : C n k A) :
      Graphs C (n+k) A.param.graph A.format 1

end SharpPeriods.Criterion
