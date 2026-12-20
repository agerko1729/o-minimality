module

public import PeriodAdmissibleBetti.Boundary

@[expose] public section

/-!
# The monodromy condition with one nonzero weight grade
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

variable {P s} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
open AdmissibleOperator (monodromy)
open AdmissibleWeights (Chain Passes candidate)
open RelativeMonodromy (Relative)
variable {γ : Path s s}

def Single (W : Filtration P l) := ∀ x i,W x i=⊥ ∨ W x i=⊤

theorem single (w : Weights W c) (a : Single W) (h : Monodromy.Conclusion P γ) :
    C2 γ W c := by
  rw [(result w h).test,(result w h).passes]
  intro i r _ _
  unfold AdmissibleWeights.Obstruction AdmissibleWeights.Test
  rcases a s i.castSucc with e | e
  · rw [e,bot_inf_eq]
    exact bot_le
  rw [e]
  exact inf_le_right.trans ((Submodule.map_mono le_top).trans le_sup_right)

theorem one {W' : Filtration P 1} {c' : Fin 1 → ℤ} (w : Weights W' c') : Single W' := by
  intro x i
  fin_cases i
  · exact Or.inl (w.first x)
  exact Or.inr (w.last x)

theorem pure (w : Weights W c) (a : Single W) {r : ℝ} (f : C(Monodromy.punctured r,Schemes.Point S))
    (h : DiscMonodromy.Meromorphic f) : All f W c :=
  fun b δ => single w a (DiscMonodromy.verified.localSystem S P r f h b δ)


end SharpPeriods.AdmissibleBetti
