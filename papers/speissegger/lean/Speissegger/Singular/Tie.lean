module

public import Speissegger.Prepare.Weights
public import Speissegger.Prepare.Relative
public import Hilbert16.Interior.SceneDominant

@[expose] public section

/-! # Two comparable terms determine a scale for the affine state -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare

variable {α : Type} {U : Generic α} {w : Point α → ℝ}

def OnScale (U : Generic α) (w : Point α → ℝ) :=
  ∃ (r : RealAt α) (l : ℝ), Bounded U r 0 ∧ (∀ᶠ t in U.base, r t ≠ 0) ∧ l ≠ 0 ∧
    Tendsto (fun x => w x / r (project x)) U.tested (𝓝 l)

theorem tie {a b : RealAt α} (ha : Factor U a) (hb : Factor U b)
    (hw : Track U w) (ht : Tendsto w U.tested (𝓝 0)) (hn : ∀ᶠ x in U.tested, w x ≠ 0)
    {j i : ℕ} (hi : j < i) {l : ℝ} (hl : l ≠ 0)
    (he : Tendsto (fun x => a (project x)*w x^i / (b (project x)*w x^j)) U.tested (𝓝 l)) :
    OnScale U w := by
  let p := i-j
  have hp : p ≠ 0 := Nat.sub_ne_zero_of_lt hi
  let r := fun t => |b t/a t| ^ (p : ℝ)⁻¹
  have hr : Factor U r := (hb.div ha).root p
  have hval (t) : r t ^ p = |b t / a t| := Real.rpow_inv_natCast_pow (abs_nonneg _) hp
  have hrel : ∀ᶠ x in U.tested, |w x / r (project x)| ^ p =
      |a (project x)*w x^i / (b (project x)*w x^j)| := by
    filter_upwards [hn] with x hx
    have hr' : 0 ≤ r (project x) := Real.rpow_nonneg (abs_nonneg _) _
    rw [abs_div,abs_of_nonneg hr',div_pow,hval]
    simp only [abs_div,abs_mul,abs_pow,p,pow_sub₀ _ (abs_ne_zero.mpr hx) hi.le]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have ho : Tendsto (fun x => |w x / r (project x)|) U.tested (𝓝 (|l| ^ (p:ℝ)⁻¹)) := by
    refine (he.abs.rpow_const (p := (p:ℝ)⁻¹) (.inl (abs_ne_zero.mpr hl))).congr' ?_
    filter_upwards [hrel] with x h
    rw [← h,Real.pow_rpow_inv_natCast (abs_nonneg _) hp]
  have ho' : Tendsto (fun x => ‖w x / r (project x)‖) U.filter (𝓝 (|l| ^ (p:ℝ)⁻¹)) :=
    ho.mono_left U.tested_le
  obtain ⟨v,hv,hu⟩ := norm_limit ho'
  have hv' : v ≠ 0 := norm_pos_iff.mp (hv.symm ▸ Real.rpow_pos_of_pos (abs_pos.mpr hl) _)
  have hu' : Tendsto (fun x => w x/r (project x)) U.tested (𝓝 v) := (hw.div hr.trace.track).lift hu
  rcases hr.either with h | h
  · obtain ⟨x,hx,he⟩ := ((U.from_base.eventually h).and (hu'.eventually_ne hv')
      |>.filter_mono U.tested_le).exists
    simp [hx] at he
  have hr0 : Bounded U r 0 := by
    apply hr.bounded
    apply project_line
    have hm := ht.div hu' hv'
    rw [zero_div] at hm
    refine hm.congr' ?_
    filter_upwards [hn,U.from_base.eventually h] with x hx hx'
    change w x / (w x / r (project x)) = r (project x)
    field_simp
  exact ⟨r,v,hr0,h,hv',hu'⟩

end Speissegger.Singular
