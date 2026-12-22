module

public import Speissegger.Subanalytic.Maps

@[expose] public section

/-!
# Order cuts over the base algebra

At a gap, a positive coordinate is never of the same scale
as a base quantity. This forces separation of distinct powers.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X}

structure Cuts (K : Algebra p) (v : X → ℝ) : Prop where
  below {g} : K.mem g → (∀ᶠ x in p.u, v x < g x) → ∀ᶠ x in p.l, v x < g x
  above {g} : K.mem g → (∀ᶠ x in p.u, g x < v x) → ∀ᶠ x in p.l, g x < v x

structure Gap (K : Algebra p) (v : X → ℝ) : Prop extends Cuts K v where
  pos : ∀ᶠ x in p.l, 0 < v x
  separate {g t} : K.mem g → (∀ᶠ x in p.l, g x ≠ 0) →
    Tendsto (fun x => v x / g x) p.l (𝓝 t) → t = 0

variable {K : Algebra p} {v g : X → ℝ}

theorem Cuts.neg (h : Cuts K v) : Cuts K (-v) where
  below hg he := by
    have hh := h.above (K.neg hg) (he.mono fun _ h => neg_lt.mp h)
    exact hh.mono fun _ h => neg_lt.mpr h
  above hg he := by
    have hh := h.below (K.neg hg) (he.mono fun _ h => lt_neg.mp h)
    exact hh.mono fun _ h => lt_neg.mpr h

theorem Cuts.shift (h : Cuts K v) (hg : K.mem g) : Cuts K (v-g) where
  below hf he := (h.below (K.add hf hg) (he.mono fun _ h => sub_lt_iff_lt_add.mp h)).mono
    fun _ h => sub_lt_iff_lt_add.mpr h
  above hf he := (h.above (K.add hf hg) (he.mono fun _ h => lt_sub_iff_add_lt.mp h)).mono
    fun _ h => lt_sub_iff_add_lt.mpr h

theorem Cuts.ratio (h : Cuts K v) (hg : K.mem g) (hn : ∀ᶠ x in p.l, 0 < g x)
    {a : ℝ} (ht : Tendsto (fun x => v x / g x) p.u (𝓝 a)) :
    Tendsto (fun x => v x / g x) p.l (𝓝 a) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · have he := (tendsto_order.mp ht).1 b hb
    have hh := h.above (K.mul (K.const b) hg)
      ((he.and (hn.filter_mono p.le)).mono fun _ h => (lt_div_iff₀ h.2).mp h.1)
    exact (hh.and hn).mono fun _ h => (lt_div_iff₀ h.2).mpr h.1
  have he := (tendsto_order.mp ht).2 b hb
  have hh := h.below (K.mul (K.const b) hg)
    ((he.and (hn.filter_mono p.le)).mono fun _ h => (div_lt_iff₀ h.2).mp h.1)
  exact (hh.and hn).mono fun _ h => (div_lt_iff₀ h.2).mpr h.1

theorem Gap.dichotomy (h : Gap K v) (hg : K.mem g) (hn : ∀ᶠ x in p.l, 0 < g x) :
    Tendsto (fun x => v x / g x) p.l (𝓝 0) ∨
    Tendsto (fun x => g x / v x) p.l (𝓝 0) := by
  by_cases hh : ∃ b : ℝ, ∀ᶠ x in p.u, v x / g x ≤ b
  · obtain ⟨b,hb⟩ := hh
    have hm : Icc (0:ℝ) b ∈ p.u.map (fun x => v x / g x) := by
      change ∀ᶠ x in p.u, 0 ≤ v x / g x ∧ v x / g x ≤ b
      filter_upwards [hb,h.pos.filter_mono p.le,hn.filter_mono p.le] with x hx hp hq
      exact ⟨(div_pos hp hq).le,hx⟩
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
    have ht := h.toCuts.ratio hg hn ha
    exact .inl (h.separate hg (hn.mono fun _ h => h.ne') ht ▸ ht)
  right
  refine tendsto_order.mpr ⟨fun b hb => ?_,fun b hb => ?_⟩
  · exact (hn.and h.pos).mono fun _ h => hb.trans (div_pos h.1 h.2)
  have he : ∀ᶠ x in p.u, b⁻¹ < v x / g x :=
    (Ultrafilter.eventually_not.mpr (fun e => hh ⟨b⁻¹,e⟩)).mono fun _ h => lt_of_not_ge h
  have hl := h.above (K.mul (K.const b⁻¹) hg)
    ((he.and (hn.filter_mono p.le)).mono fun _ h => (lt_div_iff₀ h.2).mp h.1)
  filter_upwards [hl,h.pos] with x hx hp
  exact (div_lt_iff₀ hp).mpr ((inv_mul_lt_iff₀ hb).mp hx)

end Speissegger.Subanalytic
