import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.ModelTheory.Definability
import Simultaneous.Height

/-!
# Why the preservation theorem names only one tetration

The two partial graphs would make their agreement set definable. Normalization
forces agreement at arbitrarily large heights. Injectivity of exp propagates
any disagreement to arbitrarily large heights too. This uses no regularity.
The conclusion uses the same unary pieces as CrossCheck/Challenge.lean.
-/

open Set
namespace KneserScope
set_option autoImplicit false

def Solution (f : ℝ → ℝ) : Prop :=
  f 0 = 1 ∧ ∀ t, -2 < t → f (t + 1) = Real.exp (f t)

def graph (f : ℝ → ℝ) : Set (ℝ × ℝ) := {p | -2 < p.1 ∧ f p.1 = p.2}

def agreement (f g : ℝ → ℝ) : Set ℝ := {t | -2 < t ∧ f t = g t}

def FiniteUnion (s : Set ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → Set ℝ), s = ⋃ i, U i ∧
    ∀ i, (∃ x, U i = {x}) ∨ (∃ x y, U i = Ioo x y) ∨
      (∃ y, U i = Iio y) ∨ (∃ x, U i = Ioi x) ∨ U i = univ

private lemma tail {s : Set ℝ} (h : FiniteUnion s) :
    BddAbove s ∨ ∃ x, Ioi x ⊆ s := by
  obtain ⟨n, U, rfl, hU⟩ := h
  by_cases hr : ∃ i x, Ioi x ⊆ U i
  · obtain ⟨i, x, hx⟩ := hr
    exact Or.inr ⟨x, hx.trans (subset_iUnion U i)⟩
  left
  have hb (i : Fin n) : BddAbove (U i) := by
    rcases hU i with ⟨x, hx⟩ | ⟨x, y, hxy⟩ | ⟨y, hy⟩ | ⟨x, hx⟩ | hu
    · rw [hx]
      exact bddAbove_singleton
    · rw [hxy]
      exact ⟨y, fun _ hz => hz.2.le⟩
    · rw [hy]
      exact ⟨y, fun _ hz => hz.le⟩
    · exact (hr ⟨i, x, by rw [hx]⟩).elim
    · exact (hr ⟨i, 0, by rw [hu]; exact subset_univ _⟩).elim
  choose b hb using hb
  obtain ⟨c, hc⟩ := (finite_range b).bddAbove
  refine ⟨c, fun y hy => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  exact (hb i hi).trans (hc (mem_range_self i))

private lemma shift {f g : ℝ → ℝ} (hf : Solution f) (hg : Solution g)
    {t : ℝ} (ht : -2 < t) (n : ℕ) :
    f (t + n) = g (t + n) ↔ f t = g t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htn : -2 < t + (n : ℝ) := ht.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg n))
    rw [Nat.cast_succ, ← add_assoc, hf.2 _ htn, hg.2 _ htn, Real.exp_injective.eq_iff, ih]

theorem agree_of_finiteUnion {f g : ℝ → ℝ} (hf : Solution f) (hg : Solution g)
    (h : FiniteUnion (agreement f g)) : EqOn f g (Ioi (-2)) := by
  rcases tail h with ⟨c, hc⟩ | ⟨c, hc⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt c
    have he := (shift hf hg (t := 0) (by norm_num) n).mpr (hf.1.trans hg.1.symm)
    have ha : (n : ℝ) ∈ agreement f g :=
      ⟨lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (Nat.cast_nonneg _), by simpa using he⟩
    exact (not_lt_of_ge (hc ha) hn).elim
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (c - t)
    exact (shift hf hg ht n).mp (hc (show c < t + (n : ℝ) by linarith)).2

/-- In any o-minimal structure on the reals, two definable partial graphs of
normalized solutions must coincide on their natural domain. -/
theorem simultaneous (L : FirstOrder.Language) [L.Structure ℝ]
    (ho : ∀ s : Set ℝ, (univ : Set ℝ).Definable₁ L s → FiniteUnion s)
    {f g : ℝ → ℝ} (hf : Solution f) (hg : Solution g)
    (df : (univ : Set ℝ).Definable₂ L (graph f))
    (dg : (univ : Set ℝ).Definable₂ L (graph g)) :
    EqOn f g (Ioi (-2)) := by
  apply agree_of_finiteUnion hf hg
  apply ho
  unfold Definable₂ at df dg
  unfold Definable₁
  convert (df.inter dg).image_comp (fun _ : Fin 1 => (0 : Fin 2)) using 1
  ext v
  constructor
  · rintro ⟨ht, he⟩
    refine ⟨![v 0, f (v 0)], ⟨⟨ht, rfl⟩, ⟨ht, he.symm⟩⟩, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  · rintro ⟨u, ⟨⟨ht, h₁⟩, ⟨_, h₂⟩⟩, rfl⟩
    exact ⟨ht, h₁.trans h₂.symm⟩

#print axioms simultaneous

/-!
## The principal branch in Kneser's construction

Kneser (1950, pp. 61–62) writes the backward equation (11) and forward
equation (12). The two inputs below are the backward equation and
injectivity on the open upper half-plane. They are supplied by
`Linearizes.equation` and `Linearizes.injective` in the historical
comparison. This check imports only Mathlib.
-/

open Complex

/-- For an upper point whose exponential is also upper, the forward
equation holds exactly in the first strip. -/
theorem forward_iff_strip {ζ z : ℂ} {χ : ℂ → ℂ} (hζ : ζ ≠ 0)
    (hl : ∀ w : ℂ, 0 < w.im → ζ * χ (log w) = χ w)
    (hi : InjOn χ {w | 0 < w.im}) (hz : 0 < z.im) (he : 0 < (exp z).im) :
    χ (exp z) = ζ * χ z ↔ z.im < Real.pi := by
  have hu : 0 < (log (exp z)).im := by
    rw [log_im]
    exact lt_of_le_of_ne (arg_nonneg_iff.mpr he.le)
      (fun h => he.ne' (arg_eq_zero_iff.mp h.symm).2)
  constructor
  · intro h
    have hlog : log (exp z) = z :=
      hi hu hz (mul_left_cancel₀ hζ ((hl _ he).trans h))
    rw [← hlog, log_im]
    exact arg_lt_pi_iff.mpr (Or.inr he.ne')
  · intro h
    rw [← hl _ he, log_exp ((neg_neg_of_pos Real.pi_pos).trans hz) h.le]

/-- Adding a full period to an upper fixed point keeps both points upper
and violates (12). -/
theorem forward_fails_at_translate {ζ : ℂ} {χ : ℂ → ℂ}
    (hf : exp ζ = ζ) (hu : 0 < ζ.im)
    (hl : ∀ w : ℂ, 0 < w.im → ζ * χ (log w) = χ w)
    (hi : InjOn χ {w | 0 < w.im}) :
    let z := ζ + 2 * Real.pi * I
    0 < z.im ∧ exp z = ζ ∧ χ (exp z) ≠ ζ * χ z := by
  let z := ζ + 2 * Real.pi * I
  have he : exp z = ζ := (exp_periodic ζ).trans hf
  have hb : Real.pi < z.im := by
    simp [z, mul_im, mul_re]
    linarith [Real.pi_pos]
  have hz := Real.pi_pos.trans hb
  have hζ : ζ ≠ 0 := hf ▸ exp_ne_zero ζ
  exact ⟨hz, he, fun h => hb.not_gt ((forward_iff_strip hζ hl hi hz (he.symm ▸ hu)).mp h)⟩

#print axioms forward_iff_strip
#print axioms forward_fails_at_translate

end KneserScope
