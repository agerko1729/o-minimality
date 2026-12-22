module

public import Speissegger.Subanalytic.Cuts

@[expose] public section

/-! # Separation of rational powers at a gap in the base scales -/

noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

def mon (v f : X → ℝ) (r : ℚ) (x : X) := f x * v x^(r:ℝ)

theorem mon_zero (v f : X → ℝ) : mon v f 0 = f := by ext; simp [mon]

namespace Gap
variable (h : Gap K v) {r s : ℚ}

include h in
theorem mon_mul : mon v f r * mon v g s =ᶠ[p.l] mon v (f*g) (r+s) := by
  filter_upwards [h.pos] with x hp
  simp only [mon,Pi.mul_apply,Rat.cast_add,Real.rpow_add hp]
  ring

include h in
theorem mon_div : mon v f r / mon v g s =ᶠ[p.l] mon v (f/g) (r-s) := by
  filter_upwards [h.pos] with x hp
  simp only [mon,Pi.div_apply,Rat.cast_sub,Real.rpow_sub hp,mul_div_mul_comm]

include h in
theorem mon_inv : (fun x => (mon v f r x)⁻¹) =ᶠ[p.l] mon v (fun x => (f x)⁻¹) (-r) := by
  filter_upwards [h.pos] with x hp
  simp only [mon,Rat.cast_neg,Real.rpow_neg hp.le,mul_inv_rev,mul_comm]

def separated (p : Place X) (f : X → ℝ) :=
  Tendsto f p.l (𝓝 0) ∨ Tendsto (fun x => (f x)⁻¹) p.l (𝓝 0)

include h in
theorem positive_weight (hf : K.mem f) (hr : 0 < r) : separated p (mon v f r) := by
  rcases K.either hf with hn | hn
  · left
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn] with x hx
    simp [mon,hx]
  have hr' : 0 < (r:ℝ) := Rat.cast_pos.mpr hr
  let a := fun x => |f x| ^ ((-r⁻¹:ℚ):ℝ)
  have ha : K.mem a := K.power hf _
  have hp : ∀ᶠ x in p.l, 0 < a x :=
    hn.mono fun _ h => Real.rpow_pos_of_pos (abs_pos.mpr h) _
  have hs : ∀ᶠ x in p.l, a x ^ (r:ℝ) = |f x|⁻¹ := by
    filter_upwards [hn] with x hx
    simp only [a,Rat.cast_neg,Rat.cast_inv,← Real.rpow_mul (abs_nonneg _),
      neg_mul,inv_mul_cancel₀ hr'.ne',Real.rpow_neg_one]
  rcases h.dichotomy ha hp with ht | ht
  · left
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (ht.rpow_const_nhds_zero hr').congr' ?_
    filter_upwards [h.pos,hp,hs] with x hx ha he
    simp only [Real.norm_eq_abs,mon,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _),
      Real.div_rpow hx.le ha.le,he,div_inv_eq_mul,mul_comm]
  right
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine (ht.rpow_const_nhds_zero hr').congr' ?_
  filter_upwards [h.pos,hp,hs] with x hx ha he
  rw [Real.div_rpow ha.le hx.le,he]
  simp only [Real.norm_eq_abs,mon,abs_inv,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _),
    div_eq_mul_inv,mul_inv_rev,mul_comm]

include h in
theorem weight (hf : K.mem f) (hr : r ≠ 0) : separated p (mon v f r) := by
  rcases lt_or_gt_of_ne hr with hr | hr
  · rcases h.positive_weight (K.inv hf) (neg_pos.mpr hr) with hh | hh
    · exact .inr (hh.congr' h.mon_inv.symm)
    left
    refine hh.congr' ?_
    filter_upwards [h.mon_inv (f := f) (r := r)] with x he
    rw [← he,inv_inv]
  exact h.positive_weight hf hr

include h in
theorem separated_monomials (hf : K.mem f) (hg : K.mem g) (hr : r ≠ s) :
    Tendsto (fun x => mon v f r x / mon v g s x) p.l (𝓝 0) ∨
    Tendsto (fun x => mon v g s x / mon v f r x) p.l (𝓝 0) := by
  rcases h.weight (K.div hf hg) (sub_ne_zero.mpr hr) with hh | hh
  · exact .inl (hh.congr' h.mon_div.symm)
  right
  refine hh.congr' ?_
  filter_upwards [h.mon_div (f := f) (g := g) (r := r) (s := s)] with x he
  rw [← he,Pi.div_apply,inv_div]

include h in
theorem finite_weight (hf : K.mem f) (hr : r ≠ 0) {a : ℝ}
    (ht : Tendsto (mon v f r) p.u (𝓝 a)) :
    Tendsto (mon v f r) p.l (𝓝 0) ∧ a = 0 := by
  have hg : Tendsto (mon v f r) p.l (𝓝 0) := by
    rcases h.weight hf hr with hh | hh
    · exact hh
    rcases K.either hf with hz | hn
    · exact tendsto_const_nhds.congr' (hz.mono fun x hx => by simp [mon,hx])
    have hp : Tendsto (fun _ : X => (1:ℝ)) p.u (𝓝 (a * 0)) := by
      refine (ht.mul (hh.mono_left p.le)).congr' ?_
      filter_upwards [hn.filter_mono p.le,h.pos.filter_mono p.le] with x hx hv
      exact mul_inv_cancel₀ (mul_ne_zero hx (Real.rpow_pos_of_pos hv _).ne')
    have he : (1:ℝ) = a*0 := tendsto_nhds_unique tendsto_const_nhds hp
    simp at he
  exact ⟨hg,tendsto_nhds_unique ht (hg.mono_left p.le)⟩

include h in
theorem lift_monomial (hf : K.mem f) {a : ℝ} (ht : Tendsto (mon v f r) p.u (𝓝 a)) :
    Tendsto (mon v f r) p.l (𝓝 a) := by
  by_cases hr : r = 0
  · rw [hr,mon_zero] at ht ⊢
    exact K.lift hf ht
  obtain ⟨hh,rfl⟩ := h.finite_weight hf hr ht
  exact hh

end Gap
end Speissegger.Subanalytic
