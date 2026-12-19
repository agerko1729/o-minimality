module

public import PeriodCech.Invariance
public import PeriodDiagramAtlas.Scalars

@[expose] public section

/-!
# Chartwise compatibility with coboundaries
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN MeasureTheory Filter

variable {G : Diagram.Shape} {a k n N : ℕ} {B : Diagram.Bundle G (RealSpace a)}
  {F : Diagram.Coordinates B}

open Diagram.Charted

/-- A chartwise test, including degree zero and relative
cocycles with components on intersections. -/
structure LocallyCohomologous (t : RealSpace a) (k : ℕ) (ω η θ : Forms F) : Prop where
  first : ω.Regular t k
  second : η.Regular t k
  primitive : 0 < k → θ.Regular t k.pred
  identity : ∀ n j, n+G.level j = k → ∀ (g : RealSpace n → (B.fiber t).X j) x hg he,
    chooseValue (ω n j) t (Diagram.Charted.test F t g x hg) (frame n) -
      chooseValue (η n j) t (Diagram.Charted.test F t g x hg) (frame n) =
        θ.equation t g x hg he

theorem LocallyCohomologous.realizes {t : RealSpace a} {ω η θ : Forms F}
    (h : LocallyCohomologous t k ω η θ) : Cohomologous t k ω.ambient η.ambient θ.ambient := by
  refine ⟨h.first.smooth,h.second.smooth,fun hp => (h.primitive hp).smooth,fun l j hn g x hg he => ?_⟩
  have hv : l ≠ 0 → (θ l.pred j).Regular t (range (F.place t j)) := by
    intro hp
    apply h.primitive (by omega)
    simp only [Nat.pred_eq_sub_one]
    omega
  have hs (i : G.Node) (e : G.Edge i j) : (θ l i).Regular t (range (F.place t i)) := by
    have := G.order i j e
    exact h.primitive (by omega) _ _ (by rw [Nat.pred_eq_sub_one]; omega)
  have hu : θ.equation t g x hg he = θ.ambient.pull t l j g x := by
    unfold Forms.equation Diagram.Forms.pull Diagram.Forms.derivative
    rw [boundary_eq hv,Forms.field]
    apply congrArg₂ (· + ·) rfl
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun e _ => ?_)
    rw [value_eq (hs i e),Forms.field]
    rfl
  rw [← hu,← h.identity l j hn g x hg he,Forms.field,Forms.field,
    value_eq (h.first _ _ hn),value_eq (h.second _ _ hn)]
  rfl
end SharpPeriods.Cech
