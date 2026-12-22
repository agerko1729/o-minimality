module

public import Hilbert16.Transfer.One.Estimate
public import Hilbert16.Transfer.Tree.Index
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Exponential asymptotics on right-hand complex domains

The coefficients are arbitrary polynomials. The real exponents need only be
positive, strictly increasing and unbounded. The domain for k = 1 has
quadratic boundary. We use one more term to obtain each strict estimate.
-/

@[expose] public section
noncomputable section
open Filter Set Function Topology
namespace Speissegger.Regular

def region (D : ℝ) (k : ℕ) : Set ℂ :=
  {z | D < z.re ∧ D * ‖z‖ ^ k < z.re ^ (k + 1)}

structure Series where
  rate : ℕ → ℝ
  positive : 0 < rate 0
  strict : StrictMono rate
  large : Tendsto rate atTop atTop
  coeff : ℕ → Polynomial ℂ

namespace Series
variable (s : Series)

lemma pos (j : ℕ) : 0 < s.rate j :=
  s.positive.trans_le (s.strict.monotone (Nat.zero_le _))

def term (j : ℕ) (z : ℂ) := (s.coeff j).eval z * Complex.exp ((-s.rate j : ℝ) * z)

def trunc (j : ℕ) (z : ℂ) := ∑ u ∈ Finset.range j, s.term u z

structure Represents (D : ℝ) (k : ℕ) (G : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ G (region D k)
  bound : ∀ j : ℕ, ∃ R : ℝ, ∀ z ∈ region D k, R ≤ z.re →
    ‖G z - s.trunc (j+1) z‖ ≤ Real.exp (-s.rate j * z.re)

open Hilbert16 Hilbert16.Expansion
variable {ρ : ℝ}

def spectrum (hρ : 0 < ρ) : Transfer.Index ℕ where
  rate j := s.rate j * ρ
  injective := (s.strict.mul_const hρ).injective
  finite d := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((s.large.atTop_mul_const hρ).eventually_gt_atTop d)
    exact (finite_Iio M).subset fun j hj => lt_of_not_ge fun h => (hM j h).not_ge hj

lemma cut (hρ : 0 < ρ) (d : ℝ) : ∃ j : ℕ, d < s.rate j * ρ ∧
    (s.spectrum hρ).cut d = Finset.range j := by
  classical
  have he := ((s.large.atTop_mul_const hρ).eventually_gt_atTop d).exists
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  ext m
  rw [Transfer.Index.mem_cut, Finset.mem_range]
  change s.rate m * ρ ≤ d ↔ _
  exact ⟨fun h => lt_of_not_ge fun ht => (Nat.find_spec he).not_ge
    ((mul_le_mul_of_nonneg_right (s.strict.monotone ht) hρ.le).trans h),
    fun h => le_of_not_gt (Nat.find_min he h)⟩

variable {X : Type*} {l : Filter X} {V : X → ℝ} {Q : X → ℂ}
  {D b d : ℝ} {k j : ℕ} {G : ℂ → ℂ}

lemma polynomial_bound (p : Polynomial ℂ) (hq : Subexponential l V Q)
    (hv : Tendsto V l atTop) : Subexponential l V (fun x => p.eval (Q x)) := by
  have hv' := hv.eventually_ge_atTop 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact hp.add hq
  | monomial u a =>
    simp only [Polynomial.eval_monomial]
    have ha : Subexponential l V (fun _ => a) :=
      .bounded (C := ‖a‖) (Eventually.of_forall fun _ => le_rfl) hv'
    exact ha.mul (hq.pow hv' u)

lemma term_bound (hq : Subexponential l V Q) (hv : Tendsto V l atTop)
    (hl : ∀ᶠ x in l, b * V x ≤ (Q x).re) (hd : d < s.rate j * b) :
    Estimate l V (fun x => s.term j (Q x)) d := by
  have he : Estimate l V (weight Q (-s.rate j)) (s.rate j * b) :=
    weight_bound <| hl.mono fun x hx => by
      simpa only [neg_mul, mul_assoc] using mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (s.pos j).le)
  exact he.mul_subexponential (polynomial_bound (s.coeff j) hq hv) hd

variable {s}

lemma Represents.remainder (h : s.Represents D k G)
    (hreg : ∀ᶠ x in l, Q x ∈ region D k) (hq : Subexponential l V Q) (hv : Tendsto V l atTop)
    (hb : 0 < b) (hl : ∀ᶠ x in l, b * V x ≤ (Q x).re) (hd : d < s.rate j * b) :
    Estimate l V (fun x => G (Q x) - s.trunc j (Q x)) d := by
  obtain ⟨R, hR⟩ := h.bound j
  have hs : Estimate l V (fun x => G (Q x) - s.trunc (j+1) (Q x)) (s.rate j * b) := by
    refine ⟨0, ?_⟩
    filter_upwards [hreg, hl, (hv.const_mul_atTop hb).eventually_ge_atTop R] with x hx ht hu
    refine (hR _ hx (hu.trans ht)).trans (Real.exp_le_exp.mpr ?_)
    simpa only [zero_sub, neg_mul, mul_assoc] using mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (s.pos j).le)
  refine (hs.weaken (hv.eventually_ge_atTop 0) hd.le).add_bound (s.term_bound hq hv hl hd) ?_
  refine Eventually.of_forall fun x => ?_
  rw [show G (Q x) - s.trunc j (Q x) =
    G (Q x) - s.trunc (j+1) (Q x) + s.term j (Q x) by
      simp only [trunc, Finset.sum_range_succ]; abel]
  exact norm_add_le _ _

lemma Represents.unit (h : s.Represents D k G)
    (hreg : ∀ᶠ x in l, Q x ∈ region D k) (hq : Subexponential l V Q) (hv : Tendsto V l atTop)
    (hb : 0 < b) (hl : ∀ᶠ x in l, b * V x ≤ (Q x).re) :
    ∀ᶠ x in l, ‖G (Q x)‖ ≤ 1 := by
  have hp := mul_pos s.positive hb
  simpa [trunc] using (h.remainder hreg hq hv hb hl (half_lt_self hp)).absorb hv (half_pos hp)

end Series
end Speissegger.Regular
