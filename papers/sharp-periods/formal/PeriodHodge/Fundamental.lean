module

public import PeriodHodge.Residue
public import PeriodGeometry.Lifted

@[expose] public section

/-!
# A fundamental matrix on the logarithmic half-plane

Shrink the disc, if necessary, then use Picard iteration on the
cover. No finiteness or surjectivity of the covering is required.
-/

noncomputable section

open Set Filter Matrix SharpLN.LN SharpPeriods.Exponential
open SharpPeriods.Boxes.Cover SharpPeriods.Horizontal
open scoped Topology

namespace SharpPeriods.Disc

variable {r : ℕ} {A : ℂ → Mat r} {c : ℝ}

theorem solution_on
    (ha : ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.exp c → ∀ i j, AnalyticAt ℂ (fun t => A t i j) z) :
    Nonempty (LogSolution A c) := by
  let b : ℂ := ↑(c - 1)
  let Z := fun x : Space 1 => Complex.exp b * x 0
  have za (x : Space 1) : AnalyticAt ℂ Z x :=
    analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) 0).analyticAt x)
  let S : System 1 1 r (Real.exp 1) := {
    axes := le_rfl
    radius := Real.one_lt_exp_iff.mpr zero_lt_one
    left := fun _ x => A (Z x)
    analytic := by
      intro _ i j x hx
      have hn : Z x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (hx.2 0 (by decide))
      have hl : ‖Z x‖ < Real.exp c := by
        rw [show ‖Z x‖ = ‖Complex.exp b * x 0‖ from rfl, norm_mul, Complex.norm_exp]
        calc
          _ < Real.exp b.re * Real.exp 1 := mul_lt_mul_of_pos_left (hx.1 0) (Real.exp_pos _)
          _ = _ := by simp [← Real.exp_add, b]
      exact (ha _ hn hl i j).comp (za x)
    flat := fun _ _ i j => by rw [Subsingleton.elim i j] }
  let u : ℂ → Space 1 := fun w _ => w - b
  have mem (w : ℂ) (hw : w.re < c) : u w ∈ domain 1 1 (Real.exp 1) := by
    intro i
    simp only [proj, ite_eq_left i.isLt, u, Complex.norm_exp, Real.exp_lt_exp, Complex.sub_re, b,
      Complex.ofReal_re]
    linarith
  have left (w : ℂ) : S.lifted 0 (u w) = A (Complex.exp w) := by
    change A (Complex.exp b * Complex.exp (w - b)) = _
    rw [← Complex.exp_add, add_sub_cancel]
  refine ⟨{ Y := fun w => S.normalized (u w)
            M := S.monodromy 0
            unit := fun w hw => S.connection.invertible S.normalized_spec _ (mem w hw)
            eqn := ?_
            deck := ?_ }⟩
  · intro w hw i j
    have d := slice_deriv (S.normalized_spec.1 i j _ (mem w hw)).differentiableAt 0
    change HasDerivAt _ (dm 0 S.normalized (u w) i j) (w - b) at d
    rw [S.normalized_spec.2.1 _ (mem w hw), left] at d
    have h := d.comp w ((hasDerivAt_id' w).sub_const b)
    have e (x : ℂ) : Function.update (u w) 0 (x - b) = u x := by
      funext k
      rw [Subsingleton.elim k 0, Function.update_self]
    simpa only [Function.comp_def, mul_one, e] using h
  · intro w hw
    have e : u (w + turn) = u w + circuit S.axes 0 := by
      funext k
      rw [Subsingleton.elim k (Fin.castLE S.axes 0), Pi.add_apply, circuit, Pi.single_eq_same]
      dsimp only [u]
      ring
    rw [e, S.generator _ (mem w hw)]

theorem solution_near (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) :
    ∀ᶠ c in atBot, Nonempty (LogSolution A c) := by
  have h : ∀ᶠ z in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun t => A t i j) z :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (ha i j).eventually_analyticAt))
  obtain ⟨δ, hd, hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Real.tendsto_exp_atBot.eventually (eventually_lt_nhds hd)] with c hc
  exact solution_on (fun z _ hz => hh (by rw [dist_zero_right]; exact hz.trans hc))

end SharpPeriods.Disc
