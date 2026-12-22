module

public import Speissegger.Profiles.Basic

@[expose] public section

/-!
# A common rational power and bounded coefficients

The denominator calculation adapts Alex Gerko's
`Hilbert16.Interior.Links.common`, revision
`b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2`, under 0BSD.
We sum the roots of the moduli of the coefficients to obtain
one scale for each direction of growth.
-/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Profiles

variable {α J : Type} [Fintype J]

theorem real_limit {U : Generic α} {v : RealAt α} {l : ℝ}
    (hv : RealExpr U v) (h : Tendsto v U.line (𝓝 l)) : Tendsto v U.base (𝓝 l) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · have hh := (hv.sub (RealExpr.const U a)).trace.lift_pos
      ((h.eventually_const_lt ha).mono fun _ h => sub_pos.mpr h)
    exact hh.mono fun _ h => sub_pos.mp h
  have hh := ((RealExpr.const U a).sub hv).trace.lift_pos
    ((h.eventually_lt_const ha).mono fun _ h => sub_pos.mpr h)
  exact hh.mono fun _ h => sub_pos.mp h

theorem parameter_limit {X : Type} [TopologicalSpace X] {U : Generic α} {v : α → X} {l : X}
    (h : Tendsto (fun t : Line α => v t.1) U.line (𝓝 l)) :
    Tendsto (fun t : Line α => v t.1) U.base (𝓝 l) :=
  fun s hs => U.parameter (q := fun a => v a ∈ s) (h hs)

theorem common_step (q : J → ℚ) :
    ∃ s : ℚ, 0 < s ∧ ∃ k : J → ℕ, ∀ i, 0 < k i ∧ (q i ≠ 0 → |(q i:ℝ)| = (s:ℝ)*k i) := by
  classical
  let d := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have hR : (0:ℝ) < d := by exact_mod_cast hd
  have he (i) : ∃ k : ℕ, 0 < k ∧ (q i ≠ 0 → |(q i:ℝ)| = (d:ℝ)⁻¹*k) := by
    by_cases h : q i = 0
    · exact ⟨1,by omega,fun hn => (hn h).elim⟩
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    change d = (q i).den*a at ha
    let j := (q i).num*(a:ℤ)
    have hz : (q i:ℝ)*d = (j:ℝ) := by
      have h₀ : ((q i).den:ℝ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
      unfold j
      rw [Rat.cast_def,ha,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ h₀,Int.cast_mul,Int.cast_natCast]
    have hp : 0 < |(q i:ℝ)| := abs_pos.mpr (by exact_mod_cast h)
    have hh : |(q i:ℝ)| * d = (j.natAbs:ℝ) := by
      simpa only [abs_mul,abs_of_pos hR,Nat.cast_natAbs,Int.cast_abs] using congrArg abs hz
    have hj : 0 < j.natAbs := by exact_mod_cast hh ▸ mul_pos hp hR
    exact ⟨j.natAbs,hj,fun _ => by rw [mul_comm]; exact (eq_mul_inv_iff_mul_eq₀ hR.ne').mpr hh⟩
  choose k hk using he
  exact ⟨(d:ℚ)⁻¹,by positivity,k,by simpa only [Rat.cast_inv,Rat.cast_natCast] using hk⟩

def strength (k : J → ℕ) (c : J → ℂ) : ℝ := ∑ i, ‖c i‖ ^ (k i : ℝ)⁻¹

theorem strength_nonneg (k : J → ℕ) (c : J → ℂ) : 0 ≤ strength k c :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem norm_le_strength (k : J → ℕ) (c : J → ℂ) (i : J) (hi : 0 < k i) :
    ‖c i‖ ≤ strength k c ^ k i := by
  have h : ‖c i‖ ^ (k i : ℝ)⁻¹ ≤ strength k c :=
    Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (c j)) (k j : ℝ)⁻¹)
      (Finset.mem_univ i)
  rw [← Real.rpow_inv_natCast_pow (norm_nonneg (c i)) hi.ne']
  exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h _

def normalized (k : J → ℕ) (c : J → ℂ) (i : J) : ℂ := c i / ↑(strength k c ^ k i)

theorem normalized_spec (k : J → ℕ) (c : J → ℂ) (i : J) (hi : 0 < k i) :
    ‖normalized k c i‖ ≤ 1 ∧ normalized k c i * ↑(strength k c ^ k i) = c i := by
  have h := norm_le_strength k c i hi
  rcases (pow_nonneg (strength_nonneg k c) (k i)).eq_or_lt with he | hp
  · have he' : c i = 0 := norm_eq_zero.mp (le_antisymm (he ▸ h) (norm_nonneg _))
    simp [normalized,he']
  rw [normalized,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_one hp]
  exact ⟨h,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')⟩

/-- The scaled variable tends to zero when its powers with their
original coefficients tend to zero. -/
theorem strength_limit {X : Type} {L : Filter X} (k : J → ℕ) (hk : ∀ i, 0 < k i)
    (c : X → J → ℂ) (u : X → ℝ) (hu : ∀ᶠ t in L, 0 ≤ u t)
    (h : ∀ i, Tendsto (fun t => c t i * ↑(u t ^ k i)) L (𝓝 0)) :
    Tendsto (fun t => strength k (c t) * u t) L (𝓝 0) := by
  have hlim (i) : Tendsto (fun t => ‖c t i‖ ^ (k i:ℝ)⁻¹ * u t) L (𝓝 0) := by
    have hpos : 0 < (k i:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hk i)
    have hv := ((Real.continuous_rpow_const hpos.le).tendsto 0).comp
      (show Tendsto (fun t => ‖c t i * ↑(u t ^ k i)‖) L (𝓝 0) by simpa only [norm_zero] using (h i).norm)
    rw [Real.zero_rpow hpos.ne'] at hv
    refine hv.congr' ?_
    filter_upwards [hu] with t ht
    simp only [Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg ht _),Real.mul_rpow (norm_nonneg _) (pow_nonneg ht _),
      Real.pow_rpow_inv_natCast ht (hk i).ne']
  simpa only [strength,Finset.sum_mul,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => hlim i)

end Speissegger.Profiles
