module

public import PeriodCurveComparison.Growth
public import PeriodCurveComparison.Meromorphic
public import PeriodCurveComparison.Triangular

@[expose] public section

/-!
# Algebraicity of global primitives and horizontal sections
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

variable {s : Finset ℂ} {r : ℕ} {f : ℂ → ℂ}

theorem regular_of_meromorphic (hd : ∀ z ∉ s, DifferentiableAt ℂ f z)
    (hf : ∀ x, MeromorphicAt f x) (hi : MeromorphicAt (fun z : ℂ => f z⁻¹) 0) : Regular s f := by
  induction s using Finset.induction generalizing f with
  | empty =>
    obtain ⟨p,hp⟩ := entire_polynomial (fun z => hd z (by simp)) hi
    exact (Regular.poly _ p).congr (fun z _ => (hp z).symm)
  | @insert a s _ ih =>
    obtain ⟨n,hn⟩ := hf a
    let g := fun z => (z-a)^n * f z
    have ha (x) : AnalyticAt ℂ (fun z => (z-a)^n) x := (analyticAt_id.sub analyticAt_const).pow n
    have hd' (z) (hz : z ∉ s) : DifferentiableAt ℂ g z := by
      by_cases he : z = a
      · subst z; exact hn.differentiableAt
      · exact (ha z).differentiableAt.mul (hd z (by simp [he,hz]))
    have hx : MeromorphicAt (fun z : ℂ => g z⁻¹) 0 :=
      ((analyticAt_id.meromorphicAt.inv.sub analyticAt_const.meromorphicAt).pow n).mul hi
    obtain ⟨p,q,hq⟩ := ih hd' (fun x => (ha x).meromorphicAt.mul (hf x)) hx
    refine ⟨p,q*(.X-.C a)^n,fun z hz => ?_⟩
    obtain ⟨hz,ht⟩ : z ≠ a ∧ z ∉ s := by simpa using hz
    obtain ⟨he,eq⟩ := hq z ht
    have hn := pow_ne_zero n (sub_ne_zero.mpr hz)
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    refine ⟨mul_ne_zero he hn,?_⟩
    rw [← div_div,← eq]
    exact (mul_div_cancel_left₀ _ hn).symm

theorem regular_of_definable (h : Converse.Def Boxes.Leaves (Graph s f))
    (ha : AnalyticOnNhd ℂ f (line s)) : Regular s f := by
  by_cases hc : ∃ w, ∀ z ∈ line s, f z = w
  · obtain ⟨w,hw⟩ := hc
    exact (Regular.const s w).congr fun z hz => (hw z hz).symm
  have hf := finite_level h ha hc
  exact regular_of_meromorphic (fun z hz => (ha z hz).differentiableAt)
    (meromorphic ha hf) (infinity ha hf)

theorem Nilpotent.rational {A : ℂ → Mat r} {b y : ℂ → Vector r}
    (h : Nilpotent s A) (hb : Rational s b) (hy : Solves A (line s) b y) : Rational s y := by
  intro i
  have hd : DifferentiableOn ℂ (fun z => y z i) (line s) :=
    fun z hz => (hasDerivAt_pi.mp (hy z hz) i).differentiableAt.differentiableWithinAt
  exact regular_of_definable ((h.extended hb).graph hy.augment i.succ) (hd.analyticOnNhd (open_line s))

end SharpPeriods.CurveComparison
