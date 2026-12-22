module

public import Speissegger.Subanalytic.Profile

@[expose] public section

/-! # A single rational power times a unit -/

noncomputable section
open Filter Set
open scoped Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {w f g : X → ℝ}

def Carries (_h : Gap K w) (f : X → ℝ) (r : ℚ) :=
  ∃ c v a, K.mem c ∧ Profiled K w v a ∧ a ≠ 0 ∧ f =ᶠ[p.l] mon w c r * v

namespace Carries
variable {h : Gap K w} {r s : ℚ} {a b : ℝ}

theorem congr (hf : Carries h f r) (he : f =ᶠ[p.l] g) : Carries h g r := by
  obtain ⟨c,v,a,hc,hv,ha,hh⟩ := hf
  exact ⟨c,v,a,hc,hv,ha,he.symm.trans hh⟩

theorem mono (h : Gap K w) (hf : K.mem f) (q : ℚ) : Carries h (mon w f q) q :=
  ⟨f,1,1,hf,Profiled.const K w 1,one_ne_zero,.of_forall fun _ => (mul_one _).symm⟩

theorem base (h : Gap K w) (hf : K.mem f) : Carries h f 0 := by
  simpa only [mon_zero] using mono h hf 0

theorem zero (h : Gap K w) (q : ℚ) : Carries h 0 q :=
  (mono h (K.const 0) q).congr (.of_forall fun _ => zero_mul _)

theorem unit (h : Gap K w) (hf : Profiled K w f a) (ha : a ≠ 0) : Carries h f 0 :=
  ⟨1,f,a,K.const 1,hf,ha,by rw [mon_zero,one_mul]⟩

theorem mul (hf : Carries h f r) (hg : Carries h g s) : Carries h (f*g) (r+s) := by
  obtain ⟨c,u,a,hc,hu,ha,hf⟩ := hf
  obtain ⟨d,v,b,hd,hv,hb,hg⟩ := hg
  refine ⟨c*d,u*v,a*b,K.mul hc hd,hu.mul hv,mul_ne_zero ha hb,?_⟩
  filter_upwards [hf,hg,h.mon_mul (f := c) (g := d) (r := r) (s := s)] with x hf hg he
  simp only [Pi.mul_apply,hf,hg,← he]
  ring

theorem div (hf : Carries h f r) (hg : Carries h g s) : Carries h (f/g) (r-s) := by
  obtain ⟨c,u,a,hc,hu,ha,hf⟩ := hf
  obtain ⟨d,v,b,hd,hv,hb,hg⟩ := hg
  refine ⟨c/d,u/v,a/b,K.div hc hd,hu.div hv hb,div_ne_zero ha hb,?_⟩
  filter_upwards [hf,hg,h.mon_div (f := c) (g := d) (r := r) (s := s)] with x hf hg he
  simp only [Pi.div_apply,Pi.mul_apply,hf,hg,← he]
  exact mul_div_mul_comm ..

theorem mul_unit (hf : Carries h f r) (hg : Profiled K w g a) (ha : a ≠ 0) :
    Carries h (f*g) r := by simpa only [add_zero] using hf.mul (unit h hg ha)

theorem mul_base (hf : Carries h f r) (hg : K.mem g) : Carries h (g*f) r := by
  simpa only [zero_add] using (base h hg).mul hf

theorem neg (hf : Carries h f r) : Carries h (-f) r :=
  (hf.mul_base (K.const (-1))).congr (.of_forall fun _ => neg_one_mul _)

theorem pow (hf : Carries h f r) (n : ℕ) : Carries h (fun x => f x ^ n) (r*n) := by
  induction n with
  | zero => simpa using base h (K.const 1)
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (ih.mul hf).congr (.of_forall fun _ => (pow_succ ..).symm)

theorem absPower (hf : Carries h f r) (s : ℚ) :
    Carries h (fun x => |f x| ^ (s:ℝ)) (r*s) := by
  obtain ⟨c,v,a,hc,hv,ha,he⟩ := hf
  refine ⟨_,_,_,K.power hc s,hv.comp (Prepare.analytic_absPower ha s),
    (Real.rpow_pos_of_pos (abs_pos.mpr ha) _).ne',?_⟩
  filter_upwards [he,h.pos] with x hx hp
  rw [hx,Pi.mul_apply,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  simp only [mon,Pi.mul_apply,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),
    Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hp.le _),Rat.cast_mul,Real.rpow_mul hp.le]

theorem either (hf : Carries h f r) : f =ᶠ[p.l] 0 ∨ ∀ᶠ x in p.l, f x ≠ 0 := by
  obtain ⟨c,v,a,hc,hv,ha,he⟩ := hf
  rcases K.either hc with hh | hh
  · exact .inl ((he.and hh).mono fun x hx => by simp [hx.1,mon,hx.2])
  right
  filter_upwards [he,hh,h.pos,hv.tendsto.eventually_ne ha] with x he hc hp hv
  exact he.symm ▸ mul_ne_zero (mul_ne_zero hc (Real.rpow_pos_of_pos hp _).ne') hv

theorem positive (hf : Carries h f r) (hp : ∀ᶠ x in p.u, 0 < f x) :
    ∀ᶠ x in p.l, 0 < f x := by
  obtain ⟨c,v,a,hc,hv,ha,he⟩ := hf
  have hs : ∀ᶠ x in p.l, 0 < v x / a := by
    have ht := hv.tendsto.div_const a
    rw [div_self ha] at ht
    exact ht.eventually_const_lt zero_lt_one
  have hh : ∀ᶠ x in p.l, 0 < f x ↔ 0 < c x * a := by
    filter_upwards [he,hs,h.pos] with x he hs hw
    have he' : f x = (c x * a) * (w x^(r:ℝ) * (v x/a)) := by
      rw [he,Pi.mul_apply,mon]
      field_simp
    rw [he',mul_pos_iff_of_pos_right (mul_pos (Real.rpow_pos_of_pos hw _) hs)]
  have ht := K.positive (K.mul hc (K.const a))
    ((hp.and (hh.filter_mono p.le)).mono fun _ hx => hx.2.mp hx.1)
  exact (hh.and ht).mono fun _ hx => hx.1.mpr hx.2

theorem profile (hf : Carries h f r) (ht : Tendsto f p.u (𝓝 b)) : Profiled K w f b := by
  obtain ⟨c,v,a,hc,hv,ha,hf⟩ := hf
  have he : (fun x => f x / v x) =ᶠ[p.l] mon w c r := by
    filter_upwards [hf,hv.tendsto.eventually_ne ha] with x h k
    rw [h,Pi.mul_apply,mul_div_cancel_right₀ _ k]
  have hm := (ht.div (hv.tendsto.mono_left p.le) ha).congr' (he.filter_mono p.le)
  simpa [ha] using ((Profiled.mono hc (h.lift_monomial hc hm)).mul hv).congr hf.symm

theorem finite_zero (hf : Carries h f r) (hr : r ≠ 0) (ht : Tendsto f p.u (𝓝 b)) :
    b = 0 := by
  obtain ⟨c,v,a,hc,hv,ha,hf⟩ := hf
  have he : (fun x => f x / v x) =ᶠ[p.l] mon w c r := by
    filter_upwards [hf,hv.tendsto.eventually_ne ha] with x h k
    rw [h,Pi.mul_apply,mul_div_cancel_right₀ _ k]
  have hm := (ht.div (hv.tendsto.mono_left p.le) ha).congr' (he.filter_mono p.le)
  exact (div_eq_zero_iff.mp (h.finite_weight hc hr hm).2).resolve_right ha

end Carries
end Speissegger.Subanalytic
