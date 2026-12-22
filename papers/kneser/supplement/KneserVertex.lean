import Short.KneserConstruction
import Short.RegionUnique

/-!
# The exact vertex limit in Kneser's initial region (Proposition 8.1)

The assembly in `density` and `construct` adapts `exists_density`,
`exists_extension` and `holomorphic_map` in Short. This supplement uses the repository’s Short construction, in particular
`mass_re`, the contraction on the closed chord, the sector estimates
and the uniqueness theorem. The new calculation integrates the imaginary
part of the regular kernel by a real logarithmic primitive. The resulting
endpoint mass determines the complex coefficient in `EndBound.global_limit`.
-/

noncomputable section
namespace KneserVertex
open Short Short.Kneser Short.Kneser.Seam Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

variable {L : ℂ} {y t : ℝ}

/-- Continuous even at t = y, where the divided difference S equals 1. -/
private def P (L : ℂ) (y t : ℝ) : ℝ :=
  -L.re - Real.log ‖Seed.S (u L t - u L y)‖

private theorem P_cont (pt : IsUpperFixed L) (hy : y ∈ Icc (-L.im) L.im) :
    ContinuousOn (P L y) (Icc (-L.im) L.im) := by
  have hs : Continuous (fun t : ℝ => ‖Seed.S (u L t - u L y)‖) :=
    (Seed.diff_S.continuous.comp ((u_cont L).sub continuous_const)).norm
  exact continuousOn_const.sub (hs.continuousOn.log
    (fun t ht => norm_ne_zero_iff.mpr (S_nonzero (diff_height pt ht hy))))

/-- Off the diagonal write P as a difference of log moduli. -/
private theorem P_logs (hn : exp (u L t) ≠ exp (u L y)) :
    P L y t = (log (u L t - u L y) - log (exp (u L t) - exp (u L y))).re := by
  have he : exp (u L t) - exp (u L y) =
      (u L t - u L y) * Seed.S (u L t - u L y) * exp (u L y) := by
    rw [Seed.S_eq, sub_mul, ← exp_add, sub_add_cancel, one_mul]
  have h := sub_ne_zero.mpr hn
  rw [he, mul_ne_zero_iff, mul_ne_zero_iff] at h
  rw [P, sub_re, log_re, log_re, he, norm_mul, norm_mul, norm_exp, u_re,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr h.1.1) (norm_ne_zero_iff.mpr h.1.2))
      (Real.exp_ne_zero _),
    Real.log_mul (norm_ne_zero_iff.mpr h.1.1) (norm_ne_zero_iff.mpr h.1.2), Real.log_exp]
  ring

private theorem P_deriv (pt : IsUpperFixed L) (hy : exp (u L y) = u L y)
    (ht : t ∈ Ioo (-L.im) L.im) :
    HasDerivAt (P L y) (Seed.H (u L t - u L y)).im t := by
  have hn (v : ℝ) (hv : v ∈ Ioo (-L.im) L.im) : exp (u L v) ≠ exp (u L y) := by
    rw [hy]
    intro h
    have hh := exp_u_re pt hv
    rw [h, u_re] at hh
    exact (lt_irrefl _ hh)
  have ha : u L t - u L y ∈ slitPlane := by
    right
    simp only [sub_im, u_im, sub_ne_zero]
    exact fun h => hn t ht (by rw [h])
  have hb : exp (u L t) - exp (u L y) ∈ slitPlane := by
    left
    simpa only [hy, sub_re, u_re, sub_pos] using exp_u_re pt ht
  have hc := (((u_deriv L t).sub_const (u L y)).clog_real ha).sub
    (((u_deriv L t).cexp.sub_const (exp (u L y))).clog_real hb)
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hder : (I / (u L t - u L y) - exp (u L t) * I / (exp (u L t) - exp (u L y))).re =
      (Seed.H (u L t - u L y)).im := by
    have h (w : ℂ) : (-I * w).re = w.im := by simp
    rw [H_eq' (hn t ht), ← h]
    congr 1
    ring
  rw [← hder]
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
  exact P_logs (hn v hv)

private theorem mass_im (pt : IsUpperFixed L) (hy : y ∈ Icc (-L.im) L.im)
    (hf : exp (u L y) = u L y) :
    (mass L y).im = (P L y (-L.im) - P L y L.im) / Real.pi := by
  have hi := (H_cont pt hy).intervalIntegrable_of_Icc (μ := volume) (edge_le pt)
  have he : (∫ t in -L.im..L.im, (Seed.H (u L t - u L y)).im) =
      P L y L.im - P L y (-L.im) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (edge_le pt)
      (P_cont pt hy) (fun _ ht => P_deriv pt hf ht)
      ((continuous_im.comp_continuousOn (H_cont pt hy)).intervalIntegrable_of_Icc (edge_le pt))
  rw [mass, reg, avg, sub_im, ← ofReal_inv, im_ofReal_mul, im_ofReal_mul]
  have hh : (∫ t in -L.im..L.im, Seed.H (u L t - u L y)).im =
      ∫ t in -L.im..L.im, (Seed.H (u L t - u L y)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hi).symm
  rw [hh, he, mul_im, neg_im, neg_re, I_re, I_im, sub_re]
  unfold endval P
  ring

private theorem P_opposite (ht : exp (u L t) = u L t) (hy : exp (u L y) = u L y)
    (hne : t ≠ y) : P L y t = 0 := by
  have hn : exp (u L t) ≠ exp (u L y) := by
    rw [ht, hy]
    exact fun he => hne (congrArg Complex.im he)
  rw [P_logs hn, ht, hy, sub_self, zero_re]

theorem mass_right (pt : IsUpperFixed L) :
    mass L L.im = 1 + I * L / (Real.pi : ℂ) := by
  have h : L.im ∈ Icc (-L.im) L.im := ⟨edge_le pt, le_rfl⟩
  apply Complex.ext
  · rw [mass_re pt h]
    simp [div_ofReal_re, sub_eq_add_neg, neg_div]
  · rw [mass_im pt h (exp_u_right pt),
      P_opposite (exp_u_left pt) (exp_u_right pt) (by linarith [pt.pos])]
    simp [P, Seed.S_zero, div_ofReal_im]

theorem mass_left (pt : IsUpperFixed L) :
    mass L (-L.im) = star (mass L L.im) := by
  have h : -L.im ∈ Icc (-L.im) L.im := ⟨le_rfl, edge_le pt⟩
  apply Complex.ext
  · rw [mass_re pt h, mass_right pt]
    simp [div_ofReal_re, sub_eq_add_neg, neg_div]
  · rw [mass_im pt h (exp_u_left pt),
      P_opposite (exp_u_right pt) (exp_u_left pt) (by linarith [pt.pos]), mass_right pt]
    simp [P, Seed.S_zero, div_ofReal_im, neg_div]

/-- The equation for the fixed point on the *closed* chord forces the
endpoint values. We retain those values when taking the symmetric part. -/
theorem density (pt : IsUpperFixed L) :
    ∃ g : ℂ → ℂ, ContinuousOn (fun t => g (u L t)) (Icc (-L.im) L.im) ∧
      (∀ t ∈ Ioo (-L.im) L.im, g (u L t) = 1 + op L g (u L t)) ∧
      g L = (Real.pi : ℂ) * I / L ∧ star (g (star L)) = g L := by
  let f := ContractingWith.fixedPoint (act pt) (act_contracts pt)
  have hf : act pt f = f := (act_contracts pt).fixedPoint_isFixedPt
  let g := extendLine pt f
  have he (t : ℝ) (ht : t ∈ Icc (-L.im) L.im) :
      g (u L t) = 1 + extOp L g t := by
    calc
      _ = f ⟨t,ht⟩ := extend_eq pt f ⟨t,ht⟩
      _ = act pt f ⟨t,ht⟩ := by rw [hf]
      _ = _ := rfl
  have hl : g L = 1 + g L * mass L L.im := by
    have h := he L.im ⟨edge_le pt, le_rfl⟩
    rw [extOp, ite_eq_right (by simp)] at h
    exact h
  have hr : g (star L) = 1 + g (star L) * star (mass L L.im) := by
    have h := he (-L.im) ⟨le_rfl, edge_le pt⟩
    rw [extOp, ite_eq_right (by simp), mass_left pt] at h
    exact h
  have resolve (w : ℂ) (hw : w = 1 + w * mass L L.im) :
      w = (Real.pi : ℂ) * I / L := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hL : L ≠ 0 := fun h => by simpa [h] using pt.pos
    rw [mass_right pt] at hw
    field_simp at hw ⊢
    linear_combination I * hw + w * L * I_mul_I
  refine ⟨g, ((extend_cont pt f).comp (u_cont L)).continuousOn, ?_, resolve _ hl, ?_⟩
  · intro t ht
    simpa only [extOp, ite_eq_left ht] using he t ⟨ht.1.le, ht.2.le⟩
  · rw [resolve _ hl]
    apply resolve
    simpa only [star_add, star_one, star_mul, star_star, mul_comm] using congrArg star hr

/-- The upper vertex limit and the two divergences from Proposition 8.1.
The filter includes both edges. The map is normalized by F(1) = 0. -/
def Limits (L : ℂ) (F : ℂ → ℂ) : Prop :=
  Tendsto (fun z => F z / (Real.log (1 / ‖z-L‖) : ℂ))
    (𝓝[initialRegion L] L) (𝓝 (-1 / L)) ∧
  Tendsto (fun z => (F z).im) (𝓝[initialRegion L] L) atTop ∧
  Tendsto (fun z => (F z).im) (𝓝[initialRegion L] (star L)) atBot

/-- The normalization subtracts a constant, which vanishes in the scaled limit. -/
private theorem normalized_limit {F : ℂ → ℂ}
    (h : Tendsto (fun z => qlog ‖z-L‖ • F z) (𝓝[initialRegion L] L) (𝓝 (-1 / L))) :
    Tendsto (fun z => (F z - F 1) / (Real.log (1 / ‖z-L‖) : ℂ))
      (𝓝[initialRegion L] L) (𝓝 (-1 / L)) := by
  have hd : Tendsto (fun z : ℂ => ‖z-L‖) (𝓝[initialRegion L] L) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun z : ℂ => ‖z-L‖) := by fun_prop
      simpa using (hc.tendsto L).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hz.2.2.1)
  have hh := h.sub ((qlog_zero.comp hd).smul_const (F 1))
  rw [zero_smul, sub_zero] at hh
  apply hh.congr'
  filter_upwards with z
  simp only [Function.comp_apply, real_smul, qlog, ofReal_inv, div_eq_mul_inv,
    one_mul, Real.log_inv]
  ring

/-- Keep the density explicit through the two-edge construction. -/
theorem construct (pt : IsUpperFixed L) : ∃ F, RegionData L F ∧ Limits L F := by
  obtain ⟨g,hg,he,hp,hq⟩ := density pt
  obtain ⟨A,hA,hseam,hF⟩ := unsymmetrized pt hg he
  let B := symmetrize A
  let f := symmetrize g
  have hf : ContinuousOn (fun t => f (u L t)) (Icc (-L.im) L.im) :=
    (hg.add (mirror_cont hg)).div_const _
  have han : AnalyticOnNhd ℂ B (initialRegion L) :=
    fun z hz => ((hA z hz).add (mirror_an hA z hz)).div_const
  have hs (z : ℂ) (hz : z.re = L.re) (hn : ‖z‖ < ‖L‖) :
      B (exp z) = B z + 1 := by
    have ha := hseam (star z) (by simpa using hz) (by simpa using hn)
    unfold B symmetrize mirror
    rw [hseam z hz hn, show star (exp z) = exp (star z) from (exp_conj z).symm,
      ha, star_add, star_one]
    ring
  have hi : EqOn B (transform L f) (interiorTile L) := by
    intro w hw
    have ht : star w ∈ interiorTile L := by simpa [interiorTile] using hw
    unfold B f
    rw [transform_symmetrize pt hg hw]
    unfold symmetrize mirror
    rw [hF hw, hF ht]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL : L ≠ 0 := fun h => by simpa [h] using pt.pos
  have hc : I * f L / Real.pi = -1 / L := by
    unfold f symmetrize mirror
    rw [hq, hp]
    field_simp
    linear_combination 2 * I_mul_I
  have hb : EndBound L B (-1 / L) := by
    rw [← hc]
    intro ε hε
    obtain ⟨C,hC⟩ := transform_end pt hf ε hε
    refine ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with z hz hzi
    rw [hi hzi]
    exact hz
  have hpos : 0 < (-1 / L).im := by
    simpa [div_im, neg_div] using div_pos pt.pos (Complex.normSq_pos.mpr hL)
  have hu := upper_diverges pt han hs hpos hb
  let G := fun z => B z - B 1
  have h₁ : (B 1).im = 0 := by simp [B, symmetrize, mirror]
  have hG (z : ℂ) : (G z).im = (B z).im := by simp only [G, sub_im, h₁, sub_zero]
  have hU : Tendsto (fun z => (G z).im) (𝓝[initialRegion L] L) atTop := by
    simpa only [hG] using hu
  refine ⟨G, region_of_divergence pt (han.sub analyticOnNhd_const) (sub_self _) ?_ ?_ hU,
    normalized_limit (hb.global_limit pt han hs), hU, ?_⟩
  · intro x _
    rw [hG]
    simp [B, symmetrize, mirror]
  · intro z hz hn
    dsimp only [G]
    rw [hs z hz hn]
    ring
  · have ht : Tendsto (fun z : ℂ => star z)
        (𝓝[initialRegion L] (star L)) (𝓝[initialRegion L] L) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (continuous_star.tendsto (star L)).mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with z hz
        exact star_mem_initialRegion hz
    apply (tendsto_neg_atTop_atBot.comp (hU.comp ht)).congr'
    filter_upwards with z
    simp [hG, B, symmetrize, mirror]
    ring

/-- Existence and the full limit on the closed tile with vertices omitted,
for *every* map satisfying the normalized region data. -/
def Statement : Prop :=
  (∃ L F, RegionData L F) ∧ ∀ L F, RegionData L F → Limits L F

theorem verified : Statement := by
  refine ⟨map_exists, ?_⟩
  intro L F hF
  obtain ⟨G,hG,hv,hu,hl⟩ := construct (show IsUpperFixed L from ⟨hF.1,hF.2.1,hF.2.2.1⟩)
  have he := (region_unique hG hF).2
  refine ⟨hv.congr' ?_, hu.congr' ?_, hl.congr' ?_⟩ <;>
    filter_upwards [eventually_mem_nhdsWithin] with z hz <;> rw [he hz]

end KneserVertex
