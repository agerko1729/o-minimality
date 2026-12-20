module

public import PeriodRelativeBettiMotion.Scale
public import PeriodRelativeBettiMotion.Pulse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.CauchyBound

@[expose] public section

/-!
# Continuity of complex polynomial roots across multiple roots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter Polynomial
open scoped Topology Classical

def roots (p : Polynomial ℂ) : Config := p.roots.toFinset

theorem mem_roots {p : Polynomial ℂ} (h : p ≠ 0) (z : ℂ) :
    z ∈ roots p ↔ p.eval z = 0 := Multiset.mem_toFinset.trans (Polynomial.mem_roots h)

theorem roots_card (p : Polynomial ℂ) : (roots p).card ≤ p.natDegree :=
  p.roots.toFinset_card_le.trans (Polynomial.card_roots' p)

private theorem product_bound (s : Multiset ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ s, r ≤ dist x z) :
    r ^ s.card ≤ ‖(s.map (fun x => z-x)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx : r ≤ ‖z-x‖ := by rw [← dist_eq_norm,dist_comm];exact h x (by simp)
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul hx (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))) (pow_nonneg hr.le _) (norm_nonneg _)

/-- This estimate gives lower continuity directly from factorization,
with no choice or ordering of the individual roots. -/
theorem root_near (p : Polynomial ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r)
    (hz : ‖p.eval z‖ < ‖p.leadingCoeff‖ * r^p.natDegree) :
    ∃ x ∈ roots p, dist x z < r := by
  by_contra hn
  push Not at hn
  have h := product_bound p.roots z hr (fun y hy => hn y (Multiset.mem_toFinset.mpr hy))
  have hs := IsAlgClosed.splits p
  rw [hs.eval_eq_prod_roots,norm_mul,hs.natDegree_eq_card_roots] at hz
  exact hz.not_ge (mul_le_mul_of_nonneg_left h (norm_nonneg _))

variable {B : Type} [TopologicalSpace B] {p : B → Polynomial ℂ} {n : ℕ}
  (hf : ∀ j, Continuous (fun b => (p b).coeff j)) (hd : ∀ b, (p b).natDegree = n)
  (h₀ : ∀ b, p b ≠ 0)

include hf hd in
theorem continuous_eval : Continuous (fun z : B × ℂ => (p z.1).eval z.2) := by
  simp_rw [eval_eq_sum_range,hd]
  exact continuous_finsetSum _ fun j _ => ((hf j).comp continuous_fst).mul (continuous_snd.pow _)

include hf hd in
theorem continuous_leading : Continuous (fun b => (p b).leadingCoeff) := by
  simp only [← coeff_natDegree,hd]
  exact hf n

include hf hd h₀ in
theorem continuous_bound : Continuous (fun b => ((p b).cauchyBound : ℝ)) := by
  simp only [Polynomial.cauchyBound,hd]
  have h := Continuous.finset_sup_apply (s := Finset.range n) (fun j _ => (hf j).nnnorm)
  exact NNReal.continuous_coe.comp ((h.div (continuous_leading hf hd).nnnorm
    (fun b => nnnorm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr (h₀ b)))).add continuous_const)

include hf hd h₀ in
theorem tracks_roots : Tracks (fun b => roots (p b)) where
  upper b P e := by
    let R : ℝ := (p b).cauchyBound + 1
    have hR := (continuous_bound hf hd h₀).continuousAt.eventually
      (gt_mem_nhds (show ((p b).cauchyBound : ℝ) < R from lt_add_one _))
    have ht (x : ℂ) : ∀ᶠ z in 𝓝 (b,x), (p z.1).eval z.2 = 0 → P z.2 := by
      by_cases hx : (p b).eval x = 0
      · exact ((continuous_snd.continuousAt (x := (b,x))).eventually (e x ((mem_roots (h₀ b) x).mpr hx))).mono
          fun _ h _ => h
      · exact ((continuous_eval hf hd).continuousAt.eventually_ne hx).mono fun _ hn he => (hn he).elim
    have hs := (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually
      (P := fun c x => (p c).eval x = 0 → P x) (fun x _ => ht x)
    filter_upwards [hR,hs] with c hc hs z hz
    have he := (mem_roots (h₀ c) z).mp hz
    have hl : ‖z‖ < (p c).cauchyBound := (Polynomial.IsRoot.norm_lt_cauchyBound (h₀ c) he)
    exact hs _ (by rw [Metric.mem_closedBall,dist_zero_right];exact (hl.trans hc).le) he
  lower b z hz P e := by
    obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp e
    have hs : Continuous (fun c => ‖(p c).eval z‖) :=
      ((continuous_eval hf hd).comp (continuous_id.prodMk continuous_const)).norm
    have ht : Continuous (fun c => ‖(p c).leadingCoeff‖ * r^n) :=
      (continuous_leading hf hd).norm.mul continuous_const
    have hh : ‖(p b).eval z‖ < ‖(p b).leadingCoeff‖ * r^n := by
      rw [(mem_roots (h₀ b) _).mp hz,norm_zero]
      exact mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr (h₀ b))) (pow_pos hr _)
    filter_upwards [(isOpen_lt hs ht).mem_nhds hh] with c hc
    obtain ⟨x,hx,hy⟩ := root_near (p c) z hr (by rw [hd];exact hc)
    exact ⟨x,hx,he hy⟩

end SharpPeriods.RelativeBetti.Motion
