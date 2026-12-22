module

public import Speissegger.Subanalytic.Tuple

/-! # Balancing vanishing base functions at positive integer weights -/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}


theorem Algebra.weighted (K : Algebra p) {ι : Type} [Fintype ι] {c : X → ι → ℝ}
    (hc : K.Maps c) (ht : Tendsto c p.l (𝓝 0)) (w : ι → ℕ) (hw : ∀ i, 0 < w i) :
    c =ᶠ[p.l] 0 ∨ ∃ (r : X → ℝ) (d : ι → ℝ), K.mem r ∧ Tendsto r p.l (𝓝 0) ∧
      (∀ᶠ t in p.l, r t ≠ 0) ∧ Tendsto (fun t i => c t i / r t^(w i)) p.l (𝓝 d) ∧ d ≠ 0 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact .inl (.of_forall fun _ => Subsingleton.elim _ _)
  let q := fun t i => |c t i| ^ (w i : ℝ)⁻¹
  have hp (t i) : 0 ≤ q t i := Real.rpow_nonneg (abs_nonneg _) _
  have he (t i) : q t i ^ w i = |c t i| :=
    Real.rpow_inv_natCast_pow (abs_nonneg _) (hw i).ne'
  obtain ⟨j,hj⟩ := Prepare.maximal_index p.u q
  let r := fun t => q t j
  have hr : K.mem r := K.root (K.component hc j) _
  have hb : Tendsto r p.l (𝓝 0) := by
    have h := (tendsto_pi_nhds.mp ht j).abs
    simp only [Pi.zero_apply,abs_zero] at h
    exact h.rpow_const_nhds_zero (inv_pos.mpr (by exact_mod_cast hw j))
  rcases K.either hr with hn | hn
  · left
    have hm (i : ι) : (fun t => c t i) =ᶠ[p.l] 0 := by
      apply K.zero (K.component hc i)
      filter_upwards [hj,hn.filter_mono p.le] with t h hh
      have ho : q t i = 0 := le_antisymm ((h i).trans_eq hh) (hp _ _)
      exact abs_eq_zero.mp (by rw [← he,ho,zero_pow (hw i).ne'])
    exact (eventually_all.mpr hm).mono fun _ h => funext h
  right
  have hs (i : ι) : ∃ l, Tendsto (fun t => c t i / r t^(w i)) p.l (𝓝 l) := by
    apply K.divided (K.pow hr _) (K.component hc i)
    filter_upwards [hj] with t h
    change |c t i| ≤ |q t j ^ w i|
    rw [← he,abs_of_nonneg (pow_nonneg (hp t j) _)]
    exact pow_le_pow_left₀ (hp _ _) (h i) _
  choose d hd using hs
  have hdj : |d j| = 1 := by
    refine tendsto_nhds_unique (hd j).abs (tendsto_const_nhds.congr' ?_)
    filter_upwards [hn] with t ht
    change 1 = |c t j / q t j ^ w j|
    rw [abs_div,abs_of_nonneg (pow_nonneg (hp t j) _),← he,div_self (pow_ne_zero _ ht)]
  exact ⟨r,d,hr,hb,hn,tendsto_pi_nhds.mpr hd,fun h => by simp [h] at hdj⟩

end Speissegger.Subanalytic
