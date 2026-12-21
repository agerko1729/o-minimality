module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.Analysis.Normed.Ring.Lemmas

@[expose] public section

/-!
# Height along finitely many separated scales

This is the final height count in the finite proof in §6.5. Evaluations
respect the ring operations eventually, so the input can include germs.
The proof by cancellation and minimal primes adapts the argument of
Chernikov, Kaplan and Padgett in
`AbelFormalization/SaturatedSpecializationHeight.lean`. We use Mathlib's
ideal height and ordinary limits of real sequences. We prove the count
also for relations transported through a common localization. Constructing
the scales from the jets, the Laurent change of variables and the
negligibility of the transported relations are separate steps.
-/

namespace KneserScope
open Filter
open scoped Topology

variable {R : Type*} [CommRing R]

/-- A member of the larger ideal that cancels modulo the smaller one
forces at least one extra unit of height. -/
theorem saturated_height {I J : Ideal R} (hIJ : I ≤ J) {b : R} (hb : b ∈ J)
    (cancel : ∀ a, b * a ∈ I → a ∈ I) : I.height + 1 ≤ J.height := by
  rw [J.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun P hP => ?_
  have : P.IsPrime := hP.isPrime
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (hIJ.trans hP.le)
  have : Q.IsPrime := hQ.isPrime
  have hlt : Q < P := lt_of_le_of_ne hQP (by
    intro he
    obtain ⟨a, ha, hba⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hQ (he.symm ▸ hP.le hb)
    exact ha (cancel a hba))
  exact (add_le_add (Ideal.height_mono hQ.le) le_rfl).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

/-- Bounded evaluations of each individual element. Ring identities need
only hold on tails, which may depend on the elements. -/
structure BoundedEval (R : Type*) [CommRing R] where
  val : R → ℕ → ℝ
  zero : ∀ᶠ n in atTop, val 0 n = 0
  one : ∀ᶠ n in atTop, val 1 n = 1
  add : ∀ a b, ∀ᶠ n in atTop, val (a + b) n = val a n + val b n
  mul : ∀ a b, ∀ᶠ n in atTop, val (a * b) n = val a n * val b n
  bounded : ∀ a, IsBoundedUnder (· ≤ ·) atTop (fun n => ‖val a n‖)

namespace BoundedEval

variable (E : BoundedEval R)

/-- Negligibility at a scale is decay even after multiplication by every
fixed power of the scale. For the constant scale 1 it is just decay to 0. -/
def negligible (Z : ℕ → ℝ) : Ideal R where
  carrier := {a | ∀ d : ℕ, Tendsto (fun n => E.val a n * Z n ^ d) atTop (𝓝 0)}
  zero_mem' := by
    intro d
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    filter_upwards [E.zero] with n hn
    rw [hn, zero_mul]
  add_mem' := by
    intro a b ha hb d
    have hh := (ha d).add (hb d)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [E.add a b] with n hn
    rw [hn, add_mul]
  smul_mem' := by
    intro a b hb d
    apply (isBoundedUnder_le_mul_tendsto_zero (E.bounded a) (hb d)).congr'
    filter_upwards [E.mul a b] with n hn
    rw [smul_eq_mul, hn, mul_assoc]

def vanishing : Ideal R := E.negligible (fun _ => 1)

lemma mem_vanishing (a : R) :
    a ∈ E.vanishing ↔ Tendsto (E.val a) atTop (𝓝 0) := by
  change (∀ d : ℕ, Tendsto (fun n => E.val a n * (1 : ℝ) ^ d) atTop (𝓝 0)) ↔ _
  simp

private lemma step (X Y : ℕ → ℝ) (b : R)
    (hrec : ∀ᶠ n in atTop, E.val b n * X n = 1)
    (hgap : ∀ d : ℕ, Tendsto (fun n => Y n ^ d / X n) atTop (𝓝 0)) :
    (E.negligible X).height + 1 ≤ (E.negligible Y).height := by
  have hb : b ∈ E.negligible Y := by
    intro d
    apply (hgap d).congr'
    filter_upwards [hrec] with n hn
    rw [eq_inv_of_mul_eq_one_left hn, div_eq_mul_inv, mul_comm]
  have hinc : E.negligible X ≤ E.negligible Y := by
    intro a ha d
    have hh := (ha 1).mul (hb d)
    simp only [pow_one, mul_zero] at hh
    apply hh.congr'
    filter_upwards [hrec] with n hn
    rw [mul_assoc, ← mul_assoc (X n), mul_comm (X n), hn, one_mul]
  apply saturated_height hinc hb
  intro a ha d
  apply (ha (d + 1)).congr'
  filter_upwards [hrec, E.mul b a] with n hn hm
  rw [hm, pow_succ', mul_mul_mul_comm, hn, one_mul]

/-- For h+1 scales, indexed 0 through h, the last increase uses the
reciprocal of the slowest scale tending to zero. No primality assumption
is made on any of the evaluation ideals. -/
theorem scales_height (h : ℕ) (Z : ℕ → ℕ → ℝ) (B : ℕ → R)
    (hrec : ∀ j ≤ h, ∀ᶠ n in atTop, E.val (B j) n * Z j n = 1)
    (hgap : ∀ j < h, ∀ d : ℕ, Tendsto (fun n => Z (j+1) n ^ d / Z j n) atTop (𝓝 0))
    (hlast : Tendsto (fun n => (Z h n)⁻¹) atTop (𝓝 0)) :
    (E.negligible (Z 0)).height + (↑(h+1) : ℕ∞) ≤ E.vanishing.height ∧
      E.vanishing ≠ ⊤ := by
  have chain : ∀ j ≤ h, (E.negligible (Z 0)).height + (j : ℕ∞) ≤
      (E.negligible (Z j)).height := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [Nat.cast_succ, ← add_assoc]
      exact (add_le_add (ih (Nat.le_of_succ_le hj)) le_rfl).trans
        (E.step _ _ (B j) (hrec j (Nat.le_of_succ_le hj)) (hgap j hj))
  constructor
  · rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    refine (add_le_add (chain h le_rfl) le_rfl).trans (E.step _ _ (B h) (hrec h le_rfl) ?_)
    intro d
    simpa only [one_pow, one_div] using hlast
  · intro he
    have hzero := (E.mem_vanishing 1).mp (show 1 ∈ E.vanishing by rw [he]; trivial)
    have hone : Tendsto (E.val 1) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (E.one.mono fun _ hn => hn.symm)
    exact one_ne_zero (tendsto_nhds_unique hone hzero)

/-- Suppose the original ring `A` and the ring `R` of bounded evaluations
have a common localization `L`. The ideal `H` is extended to `L` and
contracted to `R`. If this contraction is negligible at the fastest scale,
then the height of `H` plus the number of scales cannot exceed any finite
upper bound on the Krull dimension of `R`. -/
theorem localized_scales_height {A L : Type*} [CommRing A] [CommRing L]
    [Algebra A L] [Algebra R L] (S : Submonoid A) (T : Submonoid R)
    [IsLocalization S L] [IsLocalization T L] (H : Ideal A)
    (h : ℕ) (Z : ℕ → ℕ → ℝ) (B : ℕ → R)
    (hrec : ∀ j ≤ h, ∀ᶠ n in atTop, E.val (B j) n * Z j n = 1)
    (hgap : ∀ j < h, ∀ d : ℕ, Tendsto (fun n => Z (j+1) n ^ d / Z j n) atTop (𝓝 0))
    (hlast : Tendsto (fun n => (Z h n)⁻¹) atTop (𝓝 0))
    (hnegl : (H.map (algebraMap A L)).under R ≤ E.negligible (Z 0))
    (D : ℕ) (hdim : ringKrullDim R ≤ (↑(D : ℕ∞) : WithBot ℕ∞)) :
    H.height + (↑(h+1) : ℕ∞) ≤ (D : ℕ∞) := by
  let J := H.map (algebraMap A L)
  have transfer : H.height ≤ (E.negligible (Z 0)).height := calc
    H.height ≤ (J.under A).height := Ideal.height_mono Ideal.le_comap_map
    _ = J.height := IsLocalization.height_under S J
    _ = (J.under R).height := (IsLocalization.height_under T J).symm
    _ ≤ (E.negligible (Z 0)).height := Ideal.height_mono hnegl
  obtain ⟨hcount, hproper⟩ := E.scales_height h Z B hrec hgap hlast
  have hbound : E.vanishing.height ≤ (D : ℕ∞) :=
    WithBot.coe_le_coe.mp ((Ideal.height_le_ringKrullDim_of_ne_top hproper).trans hdim)
  exact (add_le_add transfer le_rfl).trans (hcount.trans hbound)

end BoundedEval
end KneserScope
