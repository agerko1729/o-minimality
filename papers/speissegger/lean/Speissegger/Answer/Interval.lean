module

public import Speissegger.Answer.UnitInterval
public import Speissegger.Answer.ClockImage

/-! # Continuous variation of the coordinate with the interval endpoints -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


theorem openInterval.endpoints {I : Set ℝ} (h : openInterval I) : ∃ a b, I = times a b := by
  obtain ⟨a,hl⟩ := lower_bound h.2.2
  obtain ⟨b,hr⟩ := upper_bound h.2.2
  refine ⟨a,b,?_⟩
  ext x
  constructor
  · intro hx
    have hm := h.1.mem_nhds hx
    have hv : I ∩ Iio x ∈ 𝓝[<] x := inter_mem (nhdsWithin_le_nhds hm) self_mem_nhdsWithin
    have hw : I ∩ Ioi x ∈ 𝓝[>] x := inter_mem (nhdsWithin_le_nhds hm) self_mem_nhdsWithin
    exact ⟨(hl x).mpr (Filter.nonempty_of_mem hv),(hr x).mpr (Filter.nonempty_of_mem hw)⟩
  intro hx
  obtain ⟨y,hy,hy'⟩ := (hl _).mp hx.1
  obtain ⟨z,hz,hz'⟩ := (hr _).mp hx.2
  exact h.2.1.out hy hz ⟨hy'.le,hz'.le⟩

namespace Interval

variable {E : Type} [TopologicalSpace E] {l u t : E → ℝ}

lemma continuous_put (hl : Continuous l) (hu : Continuous u) (ht : Continuous t)
    (h : ∀ x, Good (l x) (u x)) : Continuous (fun x => put (l x) (u x) (t x)) := by
  have hc : Continuous (fun x => fit (l x) (u x) (encode (t x))) :=
    ((hl.add hu).add ((hu.sub hl).mul (continuous_encode.comp ht))).div_const _
  exact continuous_decode.comp_continuous hc (fun x => (h x).sub ((h x).fit (in_U (t x))))

lemma continuous_get (hl : Continuous l) (hu : Continuous u) (ht : Continuous t)
    (h : ∀ x, Good (l x) (u x)) (hy : ∀ x, encode (t x) ∈ Ioo (l x) (u x)) :
    Continuous (fun x => get (l x) (u x) (t x)) := by
  have hc : Continuous (fun x => stretch (l x) (u x) (encode (t x))) :=
    (((continuous_const.mul (continuous_encode.comp ht)).sub hl).sub hu).div (hu.sub hl)
      (fun x => (sub_pos.mpr (h x).2.1).ne')
  exact continuous_decode.comp_continuous hc (fun x => (h x).stretch (hy x))

def intervalHomeo {a b : Option ℝ} (h : (times a b).Nonempty) : ℝ ≃ₜ (times a b) where
  toFun t := ⟨put (lo a) (hi b) t,(bounds _ _ _).mpr ((good h).put t)⟩
  invFun y := get (lo a) (hi b) y.val
  left_inv := (good h).get_put
  right_inv y := Subtype.ext ((good h).put_get ((bounds _ _ _).mp y.property))
  continuous_toFun := (continuous_put continuous_const continuous_const continuous_id (fun _ => good h)).subtype_mk _
  continuous_invFun := continuous_get continuous_const continuous_const continuous_subtype_val
    (fun _ => good h) (fun y => (bounds _ _ _).mp y.property)

end Interval

theorem openInterval.homeo {I : Set ℝ} (h : openInterval I) : Nonempty (ℝ ≃ₜ I) := by
  obtain ⟨a,b,rfl⟩ := h.endpoints
  exact ⟨Interval.intervalHomeo h.2.2⟩

end Speissegger.Question
