module

public import Hilbert16.Interior.Linearizer
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Real analytic jets in one state variable

The joint analyticity argument is the real analogue of
Hilbert16.Interior.ScalarJet.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior
namespace Speissegger.Descent

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {v : ℝ} {F : E × ℝ → ℝ} {k : ℕ}


def jet (F : E × ℝ → ℝ) (j : ℕ) (w : E × ℝ) := iteratedDeriv j (fun x => F (w.1,x)) w.2

def poly {k : ℕ} (a : Fin k → ℝ) (b x : ℝ) := (∑ i, a i * x^i.val) + x^k * b

structure Order (F : E × ℝ → ℝ) (p : E) (v : ℝ) (k : ℕ) : Prop where
  lower : ∀ i < k, jet F i (p,v) = 0
  active : jet F k (p,v) ≠ 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma jet_zero : jet F 0 = F := by funext w; simp [jet]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma jet_succ (F : E × ℝ → ℝ) (j : ℕ) : jet F (j+1) = Root.slope (jet F j) := by
  funext w
  unfold jet Root.slope
  rw [iteratedDeriv_succ]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] lemma jet_one : jet F 1 = Root.slope F := by rw [jet_succ F 0, jet_zero]

lemma jet_analytic (j : ℕ) {w : E × ℝ} (h : AnalyticAt ℝ F w) :
    AnalyticAt ℝ (jet F j) w := by
  induction j generalizing w with
  | zero => rwa [jet_zero]
  | succ j ih =>
    let H := fun z => fderiv ℝ (jet F j) z (0,1)
    have ha : AnalyticAt ℝ H w :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0,1):E × ℝ)).analyticAt _).comp (ih h).fderiv
    apply ha.congr
    filter_upwards [h.eventually_analyticAt] with q hq
    have hd := (ih hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' _))
    rw [jet_succ]
    exact hd.deriv.symm

lemma exists_order (ha : AnalyticAt ℝ F (p,v))
    (hn : ¬ (fun t => F (p,t)) =ᶠ[𝓝 v] 0) : ∃ k, Order F p v k := by
  let g := fun t => F (p,t)
  have h : AnalyticAt ℝ g v := ha.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ht : analyticOrderAt g v ≠ ⊤ := fun he => hn (analyticOrderAt_eq_top.mp he)
  obtain ⟨hz,hk⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h).mp
    (Nat.cast_analyticOrderNatAt ht).symm
  exact ⟨_, hz, hk⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma order_le_of_jet {j : ℕ} (h : Order F p v k) (hn : jet F j (p,v) ≠ 0) : k ≤ j :=
  le_of_not_gt fun hh => hn (h.lower _ hh)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma exists_order_le {j : ℕ} (hn : jet F j (p,v) ≠ 0) : ∃ k ≤ j, Order F p v k := by
  classical
  have he : ∃ k, jet F k (p,v) ≠ 0 := ⟨j,hn⟩
  exact ⟨Nat.find he, Nat.find_min' he hn, fun i hi => not_ne_iff.mp (Nat.find_min he hi), Nat.find_spec he⟩

lemma Order.center [CompleteSpace E] (ho : Order F p v k) (ha : AnalyticAt ℝ F (p,v)) (hk : 0 < k) :
    ∃ a : E → ℝ, AnalyticAt ℝ a p ∧ a p = v ∧ ∀ᶠ q in 𝓝 p, jet F (k-1) (q,a q) = 0 := by
  have hn : Root.slope (jet F (k-1)) (p,v) ≠ 0 := by
    rw [← jet_succ, Nat.sub_add_cancel hk]
    exact ho.active
  obtain ⟨g,hg,h₀,he,_⟩ := Root.inverse (jet_analytic (k-1) ha) (ho.lower _ (by omega)) hn
  have hh : AnalyticAt ℝ (fun y => (y,(0:ℝ))) p := analyticAt_id.prod analyticAt_const
  exact ⟨fun y => g (y,0), hg.comp_of_eq hh rfl, h₀, hh.continuousAt.tendsto.eventually he⟩

end Speissegger.Descent
