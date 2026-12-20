module

public import PeriodCurveComparison.Principal

@[expose] public section

/-!
# From the one-variable equation to the principal chart
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {r : ℕ}
variable {U : Set ℂ} {A : ℂ → Mat r} {z : ℂ} {y : ℂ → Vector r}
variable (ho : IsOpen U) (h : Hol A U)

theorem point_eval (x : SharpLN.LN.Space 1) : point (x 0) = x :=
  funext fun i => congrArg x (Subsingleton.elim 0 i)

theorem Column.onChart (hy : Column A U y) :
    Horizontal.Section (system ho h).base (system ho h).left (fun x => y (x 0)) := by
  have hg : Horizontal.HolVec (fun x : SharpLN.LN.Space 1 => y (x 0)) (system ho h).base := by
    intro i x hx
    exact (analyticAt_pi_iff.mp (hy.analytic ho _ hx) i).comp (f := fun u : SharpLN.LN.Space 1 => u 0)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt x)
  refine ⟨hg,fun j x hx => ?_⟩
  rw [Subsingleton.elim j 0]
  funext i
  have ho' := (hg i (point (x 0)) hx).differentiableAt.hasFDerivAt.comp_hasDerivAt (x 0) (point_deriv _)
  have he := ho'.unique (hasDerivAt_pi.mp (hy (x 0) hx) i)
  rw [point_eval] at he
  exact he

theorem Column.paired {k v b : ℕ} (hy : Column A U y) (Q : Horizontal.Pairing k r v b)
    {W : Set (SharpLN.LN.RealSpace k)} {p : SharpLN.LN.RealSpace k → SharpLN.LN.Space 1}
    (hw : ∀ w ∈ W, p w 0 ∈ U) :
    Continuation.Paired (system ho h) W p Q (Q.value (fun w => y (p w 0))) := by
  refine Continuation.transported_of_germs (v := fun w => y (p w 0)) ?_ (fun _ _ => rfl)
  exact fun w he => ⟨_,(system ho h).isOpen,subset_rfl,hw w he,_,hy.onChart ho h,.of_forall fun _ => rfl⟩

end SharpPeriods.CurveComparison
