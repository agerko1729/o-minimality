module

public import Speissegger.Terminal.Realize
public import Hilbert16.Interior.ClockComplete

@[expose] public section

/-!
# Real monomial sizes on a nearer clock

A complex leading coefficient need not have a selected argument.
Multiplication by the limiting unit and taking real parts gives
a signed real coefficient and a residual multiplier tending to one.
-/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal

theorem real_size {g t : ℝ} {a b : ℂ} (v : ℂ) (hb : b ≠ 0)
    (he : (g:ℂ) = a*t*b) : g*(v/b).re = (a*v).re*t := by
  have hh : (g:ℂ)*(v/b) = (a*v)*t := by rw [he]; field_simp
  simpa using congrArg Complex.re hh

variable {α ι : Type} [Fintype ι] {U : Generic α} {C : Clock U}
  {g : ι → RealAt α} (S : Scheme C (fun i t => (g i t : ℂ)))

def coeff (i : ι) (a : α) :=
  ((S.output i).coefficient a (C.center a) * S.shape S.point i).re

def size (i : ι) (t : Line α) := coeff S i t.1 * |C.offset t|^((S.output i).weight : ℝ)

def relative (i : ι) (z : S.J → ℂ) := (S.shape S.point i / S.shape z i).re

theorem relative_one (i) : relative S i S.point = 1 := by simp [relative,S.margin i]

theorem relative_analytic (i) : AnalyticAt ℝ (relative S i) S.point :=
  (Complex.reCLM.analyticAt _).comp
    (analyticAt_const.div (analyticAt_pi_iff.mp S.analytic i) (S.margin i))

theorem relative_limit (i) : Tendsto (relative S i ∘ S.args) U.line (𝓝 1) := by
  rw [← relative_one S i]
  exact (relative_analytic S i).continuousAt.tendsto.comp S.limit

theorem size_eq {i : ι} {t : Line α} (ht : C.τ t = |C.offset t|)
    (hn : S.shape (S.args t) i ≠ 0)
    (he : (g i t:ℂ) = C.value (S.output i) t * S.shape (S.args t) i) :
    g i t * relative S i (S.args t) = size S i t := by
  change (g i t:ℂ) = (S.output i).coefficient t.1 (C.center t.1) *
    ↑(C.τ t ^ ((S.output i).weight:ℝ)) * S.shape (S.args t) i at he
  rw [ht] at he
  exact real_size _ hn he

theorem size_line (i : ι) :
    ∀ᶠ t in U.line, g i t * relative S i (S.args t) = size S i t := by
  filter_upwards [C.abs_eq.filter_mono U.line_le,(S.unit_limit i).eventually_ne (S.margin i),
    S.formula.filter_mono U.line_le] with t ht hn he
  exact size_eq S ht hn (he i)

theorem size_tested (i : ι) :
    ∀ᶠ x in U.tested, g i (project x) * relative S i (S.args (project x)) = size S i (project x) := by
  have hs := (analyticAt_pi_iff.mp S.analytic i).continuousAt.tendsto.comp S.lim
  filter_upwards [U.from_base.eventually C.abs_eq,hs.eventually_ne (S.margin i),
    U.from_base.eventually S.formula] with x ht hn he
  exact size_eq S ht hn (he i)

end Speissegger.Terminal

namespace Speissegger.Prepare
open Speissegger.Terminal

variable {α : Type} {U : Generic α} {G : RealAt α}

theorem Factor.monomial (hG : Factor U G) (hn : ∀ᶠ t in U.base, G t ≠ 0) (old : α → ℝ) :
    ∃ C : Clock U, C.nearer old ∧ ∃ A : α → ℝ, ∃ r : ℚ, (∀ᶠ t in U.base, A t.1 ≠ 0) ∧
      Bounded U (fun t => G t / (A t.1 * |C.offset t|^(r:ℝ))) 1 := by
  have h := hG
  obtain ⟨q,v,b,hq,hv,hb,he⟩ := h
  obtain ⟨C,hC,⟨S⟩⟩ := Scheme.raw (fun _ : Unit => hq.expr.control) old
  let A := fun a => coeff S () a * b
  let r := (S.output ()).weight
  let m := fun t : Line α => A t.1 * |C.offset t|^(r:ℝ)
  have hm : RealExpr U m := (RealExpr.parameter U A).mul (C.expr_offset.absPower r)
  have hs := relative_limit S ()
  have hu : ∀ᶠ t in U.line, m t = q t * (relative S () (S.args t) * b) := by
    filter_upwards [size_line S ()] with t ht
    rw [← mul_assoc,ht]
    unfold m A r size
    ring
  have hh : ∀ᶠ t in U.line, q t ≠ 0 := by
    filter_upwards [hn.filter_mono U.line_le,he.filter_mono U.line_le] with t hn he
    exact left_ne_zero_of_mul (he ▸ hn)
  have hA : ∀ᶠ (t : Line α) in U.line, A t.1 ≠ 0 := by
    filter_upwards [hu,hs.eventually_ne one_ne_zero,hh] with t hu hs hh
    exact left_ne_zero_of_mul (show m t ≠ 0 from hu.symm ▸ mul_ne_zero hh (mul_ne_zero hs hb))
  refine ⟨C,hC,A,r,U.parameter (q := fun a => A a ≠ 0) hA,(hG.div (Factor.expr hm)).bounded ?_⟩
  have hk : Tendsto (fun t => v t / (relative S () (S.args t) * b)) U.line (𝓝 1) := by
    have ht := (hv.tendsto.mono_left U.line_le).div (hs.mul_const b) (by simpa using hb)
    rw [one_mul,div_self hb] at ht
    exact ht
  refine hk.congr' ?_
  filter_upwards [hu,he.filter_mono U.line_le,hh] with t hu he hh
  simp only [Pi.div_apply,hu,he,Pi.mul_apply,mul_div_mul_left _ _ hh]

end Speissegger.Prepare
