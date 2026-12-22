module

public import Speissegger.Prepare.Weights
public import Speissegger.Prepare.Relative

@[expose] public section

/-!
# The two alternatives for a prepared polynomial

Either the leading term dominates every lower coefficient at the state
or a common scale makes the state bounded and preserves a lower term.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type} {k : ℕ}

structure Scale (U : Generic α) (c : Line α → Fin k → ℝ) (w : Point α → ℝ) where
  r : RealAt α
  small : Bounded U r 0
  nz : ∀ᶠ t in U.base, r t ≠ 0
  d : Fin k → ℝ
  normalized : Bounded U (fun t i => c t i / r t^(k-i.val)) d
  active : d ≠ 0
  y : ℝ
  limit : Tendsto (fun x => w x / r (project x)) U.tested (𝓝 y)

namespace Scale
variable {U : Generic α} {c : Line α → Fin k → ℝ} {w : Point α → ℝ}

theorem compare (hc : Bounded U c 0) (ht : Track U w) :
    (∀ i, Tendsto (fun x => c (project x) i / w x^(k-i.val)) U.tested (𝓝 0)) ∨
      Nonempty (Scale U c w) := by
  rcases weighted_scale hc (fun i => k-i.val) (fun i => Nat.sub_pos_of_lt i.isLt) with
    h | ⟨r,d,hb,hn,hd,ha⟩
  · left
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [U.from_base.eventually h] with x hx
    simp [hx]
  rcases compare_tracked ht hb.trace.track with h | ⟨y,h⟩
  · left
    intro i
    have hh := (((hd.component i).tendsto.comp U.from_base).mul (h.pow (k-i.val)))
    rw [zero_pow (Nat.sub_pos_of_lt i.isLt).ne',mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [U.from_base.eventually hn] with x hx
    simp only [Function.comp_apply,div_pow]
    exact div_mul_div_cancel₀ (pow_ne_zero _ hx)
  exact .inr ⟨⟨r,hb,hn,d,hd,ha,y,h⟩⟩

variable (S : Scale U c w)

def change (r' : RealAt α) (h : Factor U r') (hn : ∀ᶠ t in U.base, r' t ≠ 0)
    (hrel : Bounded U (fun t => S.r t / r' t) 1) : Scale U c w where
  r := r'
  small := by
    apply h.bounded
    have h := S.small.tendsto.div hrel.tendsto one_ne_zero
    simp only [zero_div] at h
    refine (h.mono_left U.line_le).congr' ?_
    filter_upwards [S.nz.filter_mono U.line_le,hn.filter_mono U.line_le] with t ht ht'
    change S.r t / (S.r t / r' t) = r' t
    field_simp
  nz := hn
  d := S.d
  normalized := by
    apply Bounded.pi
    intro i
    have hp := hrel.comp (v := fun x : ℝ => x^(k-i.val)) (analyticAt_id.pow _)
    have hh := (S.normalized.component i).mul hp
    simp only [one_pow,mul_one] at hh
    refine hh.congr ?_
    filter_upwards [S.nz] with t ht
    change c t i / S.r t ^ _ * (S.r t / r' t) ^ _ = _
    rw [div_pow,div_mul_div_cancel₀ (pow_ne_zero _ ht)]
  active := S.active
  y := S.y
  limit := by
    have h := S.limit.mul (hrel.tendsto.comp U.from_base)
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [U.from_base.eventually S.nz] with x hx
    exact div_mul_div_cancel₀ hx

theorem zero (i : Fin k) (hi : ∀ᶠ t in U.base, c t i = 0) : S.d i = 0 := by
  apply tendsto_nhds_unique ((S.normalized.component i).tendsto.mono_left U.line_le)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hi.filter_mono U.line_le] with t h
  simp [h]

end Scale
end Speissegger.Prepare
