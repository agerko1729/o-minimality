module

public import Speissegger.Descent.Equation
public import Speissegger.Prepare.Scale
public import Speissegger.Terminal.Asymptotic

/-! # Choose a monomial scale with exact logarithmic derivative -/

@[expose] public section
noncomputable section

open Set Filter Function Topology Hilbert16.Interior Hilbert16.Interior.Scene
open Speissegger.Prepare Speissegger.Terminal
namespace Speissegger.Descent

variable {S : Scalar.System} {U : Generic S.Index} {k : ℕ}


section
variable {α : Type} {U : Generic α}

lemma monomial_rate (C : Clock U) (a : α → ℝ) (q : ℝ) :
    let f := fun t : Line α => a t.1 * |C.offset t|^q
    ∀ᶠ t in U.base, C.offset t * dx f t = q * f t := by
  dsimp only
  filter_upwards [C.valid] with t ht
  let c := C.center t.1
  let g := fun x => Real.exp (Real.log (x-c)*q)
  have hn : t.2 - c ≠ 0 := ht
  have he : (fun x : ℝ => |x-c|^q) =ᶠ[𝓝 t.2] g := by
    filter_upwards [(continuousAt_id.sub continuousAt_const).eventually_ne hn] with x hx
    change x-c ≠ 0 at hx
    change |x-c|^q = Real.exp (Real.log (x-c)*q)
    rw [Real.rpow_def_of_pos (abs_pos.mpr hx), Real.log_abs]
  have hg : HasDerivAt g (g t.2 * (1 / (t.2-c) * q)) t.2 :=
    ((((hasDerivAt_id' t.2).sub_const c).log hn).mul_const q).exp
  have hv := ((hg.congr_of_eventuallyEq he).const_mul (a t.1)).deriv
  change (t.2-c) * deriv (fun x : ℝ => a t.1 * |x-c|^q) t.2 = q * (a t.1 * |t.2-c|^q)
  rw [hv, he.eq_of_nhds]
  field_simp

lemma monomial_scale {a : Line α → Fin k → ℝ} {w : Point α → ℝ}
    (L : Prepare.Scale U a w) (old : α → ℝ) :
    ∃ (P : Prepare.Scale U a w) (C : Clock U) (γ : ℝ), C.nearer old ∧
      ∀ᶠ t in U.base, C.offset t * dx P.r t = γ * P.r t := by
  obtain ⟨C,hC,A,q,hA,hh⟩ := L.small.factor.monomial L.nz old
  let f := fun t : Line α => A t.1 * |C.offset t|^(q:ℝ)
  have hf : Factor U f := .expr ((RealExpr.parameter U A).mul (C.expr_offset.absPower q))
  have hn : ∀ᶠ t in U.base, f t ≠ 0 := by
    filter_upwards [hA,C.valid] with t ha hc
    exact mul_ne_zero ha (Real.rpow_pos_of_pos (abs_pos.mpr hc) _).ne'
  exact ⟨L.change f hf hn hh, C, q, hC, monomial_rate C A q⟩

lemma Controlled.nearer {old : α → ℝ} {G : RealAt α} (h : Controlled U old G)
    (hG : Factor U G) {C : Clock U} (hC : C.nearer old) : ∃ l, Bounded U (C.offset * G) l := by
  obtain ⟨l, hl⟩ := h
  have hh := (hl.tendsto.abs.eventually_le_const (lt_add_one _)).filter_mono U.line_le
  apply ((Factor.expr C.expr_offset).mul hG).of_bounded (r := |l|+1)
  filter_upwards [hC.filter_mono U.line_le,hh] with t hc hh
  rw [abs_mul] at hh
  rw [Pi.mul_apply, abs_mul]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans hh

lemma Controlled.smaller {old : α → ℝ} {G r : RealAt α} (h : Controlled U old G)
    (hG : Factor U G) {C : Clock U} (hC : C.nearer old) (hr : Bounded U r 0) (hk : 2 ≤ k) :
    Bounded U (C.offset * (fun t => G t * r t ^ (k-1))) 0 := by
  obtain ⟨l,hl⟩ := h.nearer hG hC
  have h' := hl.mul (hr.comp (v := fun x : ℝ => x^(k-1)) (analyticAt_id.fun_pow _))
  rw [zero_pow (by omega : k-1 ≠ 0), mul_zero] at h'
  exact h'.congr (.of_forall fun _ => mul_assoc _ _ _)

end
end Speissegger.Descent
