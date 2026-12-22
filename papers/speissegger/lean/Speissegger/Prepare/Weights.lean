module

public import Speissegger.Prepare.Algebra
public import Speissegger.Prepare.Maximum

@[expose] public section

/-! # Balancing finitely many vanishing coefficients at prescribed weights -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α ι : Type} {U : Generic α} [Fintype ι]

theorem Factor.root {f : RealAt α} (h : Factor U f) (n : ℕ) :
    Factor U (fun x => |f x| ^ (n : ℝ)⁻¹) := by
  simpa only [Rat.cast_inv,Rat.cast_natCast] using h.absPower (n : ℚ)⁻¹

theorem weighted_scale {c : Line α → ι → ℝ} (hc : Bounded U c 0) (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) :
    c =ᶠ[U.base] 0 ∨ ∃ (r : RealAt α) (d : ι → ℝ),
      Bounded U r 0 ∧ (∀ᶠ t in U.base, r t ≠ 0) ∧
      Bounded U (fun t i => c t i / r t^(w i)) d ∧ d ≠ 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · exact .inl (.of_forall fun _ => Subsingleton.elim _ _)
  let q := fun t i => |c t i| ^ (w i : ℝ)⁻¹
  have hp (t i) : 0 ≤ q t i := Real.rpow_nonneg (abs_nonneg _) _
  have he (t i) : q t i ^ w i = |c t i| :=
    Real.rpow_inv_natCast_pow (abs_nonneg _) (hw i).ne'
  obtain ⟨j,hj⟩ := maximal_index U.line q
  let r := fun t => q t j
  have hr : Factor U r := (hc.component j).factor.root _
  have hb : Bounded U r 0 := by
    apply hr.bounded
    have h := ((hc.component j).tendsto.mono_left U.line_le).abs
    simp only [Pi.zero_apply,abs_zero] at h
    exact h.rpow_const_nhds_zero (inv_pos.mpr (by exact_mod_cast hw j))
  rcases hr.either with hn | hn
  · left
    have hm (i : ι) : (fun t => c t i) =ᶠ[U.base] 0 := by
      apply (hc.component i).factor.lift_zero
      filter_upwards [hj,hn.filter_mono U.line_le] with t h hh
      have ho : q t i = 0 := le_antisymm ((h i).trans_eq hh) (hp _ _)
      exact abs_eq_zero.mp (by rw [← he,ho,zero_pow (hw i).ne'])
    exact (eventually_all.mpr hm).mono fun _ h => funext h
  right
  have hs (i : ι) : ∃ l, Bounded U (fun t => c t i / r t^(w i)) l := by
    apply (hr.pow _).divided (hc.component i).factor
    filter_upwards [hj] with t h
    change |c t i| ≤ |q t j ^ w i|
    rw [← he,abs_of_nonneg (pow_nonneg (hp t j) _)]
    exact pow_le_pow_left₀ (hp _ _) (h i) _
  choose d hd using hs
  have hdj : |d j| = 1 := by
    refine tendsto_nhds_unique ((hd j).tendsto.mono_left U.line_le).abs
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hn.filter_mono U.line_le] with t ht
    change 1 = |c t j / q t j ^ w j|
    rw [abs_div,abs_of_nonneg (pow_nonneg (hp t j) _),← he,div_self (pow_ne_zero _ ht)]
  exact ⟨r,d,hb,hn,Bounded.pi hd,fun h => by simp [h] at hdj⟩

end Speissegger.Prepare
