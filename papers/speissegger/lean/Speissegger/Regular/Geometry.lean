module

public import Speissegger.Regular.Expansion
public import Hilbert16.Flags.Freezing.Slope

/-!
# Location of a moving clock

The lower bound on the cosine, together with exponential growth of the real
part, puts every bounded perturbation of a positive clock inside a region
with boundary of sublinear power growth.
-/

@[expose] public section
noncomputable section
open Filter Set Function Topology
open Hilbert16 Hilbert16.Flags Hilbert16.Flags.Layout

namespace Speissegger.Regular

variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i : Fin (n+1)} {j : ℕ}

lemma radial_estimate (i : Fin (n+1)) (j : ℕ) :
    ∀ᶠ x in T.points j (T.zone i), T.modulus i x ≤ 2 * T.val i x ^ T.N * T.re i x := by
  filter_upwards [T.here j (T.zone i)] with x hx
  let D := T.D x.1
  obtain ⟨q, hq, hb⟩ := (D.motion i).buffer _ hx.1
  have h := (D.strip i _ (D.zone_sector i hx.1)).poly q hq hb
  change 1 ≤ 2 * Real.cos (T.logScale i x).im * T.val i x ^ D.N at h
  rw [(T.common x.1).2] at h
  rw [show T.re i x = T.modulus i x * Real.cos (T.logScale i x).im from Complex.exp_re _]
  calc
    _ ≤ T.modulus i x * (2 * Real.cos (T.logScale i x).im * T.val i x ^ T.N) :=
      le_mul_of_one_le_right (Real.exp_pos _).le h
    _ = _ := by ring

lemma radial_power (i : Fin (n+1)) (j k : ℕ) (D : ℝ) (hD : 0 ≤ D) :
    ∀ᶠ x in T.points j (T.zone i), D * T.modulus i x ^ k < T.re i x ^ (k+1) := by
  have h := (T.val_large i j (T.zone i)).eventually
    (Defects.poly_exp (D * 2^k + 1) (T.N * k) (by norm_num : 0 < (1/2:ℝ)))
  filter_upwards [radial_estimate T i j, h, T.re_exp i j,
    (T.val_large i j _).eventually_gt_atTop 0] with x hx ht hr hv
  rw [one_div_mul_eq_div] at ht
  have hp : 0 < T.re i x := (Real.exp_pos _).trans_le hr
  have hh : D * 2^k * T.val i x ^ (T.N*k) < T.re i x :=
    (mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos hv _)).trans_le (ht.trans hr)
  calc
    _ ≤ D * (2 * T.val i x ^ T.N * T.re i x) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hx _) hD
    _ = (D * 2^k * T.val i x ^ (T.N*k)) * T.re i x ^ k := by rw [mul_pow, mul_pow, pow_mul];ring
    _ < T.re i x * T.re i x ^ k := mul_lt_mul_of_pos_right hh (pow_pos hp _)
    _ = _ := (pow_succ' _ _).symm

variable {X : Type*} {u : Filter X} {π : X → β × ℂ} {Q : X → ℂ}
  {D b C : ℝ} {k : ℕ}

lemma inside (ht : Tendsto π u (T.points j (T.zone i))) (hb : 0 < b) (hC : 0 ≤ C)
    (hl : ∀ᶠ x in u, b * T.re i (π x) ≤ (Q x).re)
    (hu : ∀ᶠ x in u, ‖Q x‖ ≤ C * T.modulus i (π x)) :
    ∀ᶠ x in u, Q x ∈ region D k := by
  let d := |D| * C^k / b^(k+1)
  have h := ht.eventually (radial_power T i j k d (by dsimp [d]; positivity))
  have hv := (T.re_large i j).comp ht
  filter_upwards [hl, hu, h, (hv.const_mul_atTop hb).eventually_gt_atTop D,
    hv.eventually_ge_atTop 0] with x hl hu h hp hv
  refine ⟨hp.trans_le hl, ?_⟩
  unfold d at h
  rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos hb _)] at h
  calc
    _ ≤ |D| * ‖Q x‖ ^ k := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |D| * (C * T.modulus i (π x)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (abs_nonneg _)
    _ < (b * T.re i (π x)) ^ (k+1) := by rw [mul_pow, mul_pow]; linarith only [h]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hb.le hv) hl _

lemma subexp (ht : Tendsto π u (T.points j (T.zone i)))
    (hu : ∀ᶠ x in u, ‖Q x‖ ≤ C * T.modulus i (π x)) :
    Expansion.Subexponential u (fun x => T.re i (π x)) Q := by
  intro a ha
  refine ⟨C, ?_⟩
  filter_upwards [hu, ht.eventually (T.log_small i j ha)] with x h hx
  rw [neg_mul, sub_neg_eq_add, Real.exp_add]
  exact h.trans (mul_le_mul (by linarith [Real.add_one_le_exp C]) (Real.exp_le_exp.mpr hx)
    (Real.exp_pos _).le (Real.exp_pos _).le)

end Speissegger.Regular
