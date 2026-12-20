module

public import PeriodMarkedDisc.Monodromy
public import PeriodMarkedWeights

@[expose] public section

/-!
# Removing the actual monodromy gives a holomorphic limiting Hodge graph
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false


open MarkedWeights
variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m)
variable {r : ℝ} (g : C(punctured r,S))
variable {f : Data n m} (p : Parts f) (h : p.Valid r) (e : Reads F g f)

theorem change (x : S) (A B : ArrayLog n m) :
    (graph F x B).map (1+shear F x A)=graph F x (A+B) := by
  rw [MarkedWeights.graph,Submodule.map_span,← Set.range_comp]
  apply congrArg (fun z => Submodule.span ℂ (range z))
  funext i
  have t : shear F x A (shift F x (B i))=0 := kills F x A (shift_mem F x _)
  simp only [comp_apply,LinearMap.add_apply,Module.End.one_apply,Family.frame_right,
    map_sub,shear_right,t,Pi.add_apply,shift_add]
  abel

def limiting (v : left r) (z : ℂ) := p.log v.val-p.regular z

theorem analytic (v : left r) : AnalyticAt ℂ (limiting p v) 0 :=
  analyticAt_const.sub (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (p i j).holomorphic)

/-- Move the Hodge step back to a fixed stalk. Its logarithm is removed
by the exponential of the square-zero monodromy logarithm. -/
theorem untwist (h : p.Valid r) (e : Reads F g f) {u v : left r}
    (δ : Path (g (parameter r u)) (g (parameter r v)))
    (a : Lifted (g.comp (parameter r)) u v δ) :
    ((top F (g (parameter r u))).map (F.move δ).toLinearMap).map
      (1+(u.val/Exponential.turn) •
        AdmissibleLog.normalized 2 1 (T F ((AdmissibleBetti.turn v).map g.continuous)))=
    graph F (g (parameter r v)) (limiting p v (Complex.exp u.val)) := by
  have ht : Exponential.turn≠0 := PuncturePeriods.turn_ne
  rw [monodromy F g p h e,smul_smul,div_mul_cancel₀ _ ht,← homogeneous,
    ← graph_zero,MarkedWeights.image,add_zero,path F g p h e a,change]
  apply congrArg
  dsimp only [limiting,Parts.log]
  abel

theorem opposed (v : left r) (z : ℂ) :
    IsCompl (bottom F (g (parameter r v))) (graph F (g (parameter r v)) (limiting p v z)) :=
  complement F _ _


end SharpPeriods.MarkedDisc
