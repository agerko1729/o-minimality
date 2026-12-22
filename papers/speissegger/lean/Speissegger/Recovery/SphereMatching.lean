module

public import Speissegger.Recovery.SphereBalls

@[expose] public section

/-!
# Oriented neighborhoods of a reference path

Two paths traversing the same ordered list of small balls can be
matched by an increasing piecewise affine change of time. Conversely,
slightly enlarging the balls admits every sufficiently close path,
including after a continuous strictly increasing change of time.
-/

noncomputable section
open Set Dulac

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {A : Type} {γ η : ℝ → Space} {s t u v r δ ε : ℝ} {cs : List Space}

def InBalls (γ : ℝ → Space) (r : ℝ) : List Space → ℝ → ℝ → Prop
  | [], s, t => s = t
  | c::cs, s, t => ∃ u, s < u ∧ MapsTo γ (Icc s u) (Metric.ball c r) ∧ InBalls γ r cs u t

theorem inBalls_tracks (a : A) (D : Space → Set Space) : InBalls γ r cs s t ↔ Tracks a γ (ballWord D r cs) s t := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    constructor
    · rintro ⟨u,h,hm,hh⟩
      exact ⟨u,h,hm (left_mem_Icc.mpr h.le),fun _ hz => hm (Ioo_subset_Icc_self hz),
        hm (right_mem_Icc.mpr h.le),ih.mp hh⟩
    rintro ⟨u,h,hl,hm,hr,hh⟩
    refine ⟨u,h,?_,ih.mpr hh⟩
    intro q hq
    rcases hq.1.eq_or_lt with rfl | h₁
    · exact hl
    rcases hq.2.eq_or_lt with rfl | h₂
    · exact hr
    exact hm _ ⟨h₁,h₂⟩

theorem InBalls.le (h : InBalls γ r cs s t) : s ≤ t := ((inBalls_tracks () (fun _ => ∅)).mp h).le

theorem InBalls.ne_nil (h : InBalls γ r cs s t) (hst : s < t) : cs ≠ [] := by
  rintro rfl
  exact hst.ne h

theorem balls_cover (hc : ContinuousOn γ (Icc s t)) (hst : s < t) (hr : 0 < r) :
    ∃ cs, InBalls γ r cs s t := by
  obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) r hr
  let ρ := d / 2
  have hρ : 0 < ρ := half_pos hd
  have small {u v} (hu : s ≤ u) (huv : u ≤ v) (hv : v ≤ t) (hsize : v-u ≤ ρ) :
      MapsTo γ (Icc u v) (Metric.ball (γ u) r) := by
    intro q hq
    apply hclose _ (Icc_subset_Icc hu hv hq) _ ⟨hu,huv.trans hv⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hq.1)]
    dsimp [ρ] at hsize
    linarith [hq.2]
  have hind (n : ℕ) (u : ℝ) (hu : s ≤ u) (hut : u < t) (hn : t-u ≤ (n:ℝ)*ρ) :
      ∃ cs, InBalls γ r cs u t := by
    induction n generalizing u with
    | zero => simp only [Nat.cast_zero,zero_mul] at hn; linarith
    | succ n ih =>
      by_cases h : t-u ≤ ρ
      · exact ⟨[γ u],t,hut,small hu hut.le le_rfl h,rfl⟩
      have hl : u < u+ρ := lt_add_of_pos_right _ hρ
      have hr' : u+ρ < t := by linarith
      have hn' : t-(u+ρ) ≤ (n:ℝ)*ρ := by rw [Nat.cast_succ,add_mul,one_mul] at hn; linarith
      obtain ⟨cs,hcs⟩ := ih _ (hu.trans hl.le) hr' hn'
      exact ⟨γ u :: cs,u+ρ,hl,small hu hl.le hr'.le (by linarith),hcs⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/ρ)
  exact hind n s le_rfl hst ((div_lt_iff₀ hρ).mp hn).le

/-- The witness restricts to an increasing homeomorphism of the two
intervals, by the intermediate value theorem and compactness. -/
def Near (γ η : ℝ → Space) (s t u v ε : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f (Icc s t) ∧ StrictMonoOn f (Icc s t) ∧ f s = u ∧ f t = v ∧
    ∀ q ∈ Icc s t, dist (η (f q)) (γ q) < ε

theorem InBalls.move (h : InBalls γ r cs s t) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc s t)) (hm : StrictMonoOn f (Icc s t))
    (hd : ∀ q ∈ Icc s t, dist (η (f q)) (γ q) < δ) :
    InBalls η (r+δ) cs (f s) (f t) := by
  induction cs generalizing s with
  | nil => exact congrArg f h
  | cons c cs ih =>
    obtain ⟨u,hs,h₀,hrest⟩ := h
    have hu := hrest.le
    have hi : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu
    have hj : Icc u t ⊆ Icc s t := Icc_subset_Icc hs.le le_rfl
    refine ⟨f u,hm ⟨le_rfl,hs.le.trans hu⟩ ⟨hs.le,hu⟩ hs,?_,
      ih hrest (hc.mono hj) (hm.mono hj) (fun q hq => hd q (hj hq))⟩
    intro q hq
    obtain ⟨p,hp,rfl⟩ := intermediate_value_Icc hs.le (hc.mono hi) hq
    have hp' : dist (γ p) c < r := h₀ hp
    change dist (η (f p)) c < r+δ
    linarith [dist_triangle (η (f p)) (γ p) c,hd p (hi hp)]

theorem InBalls.near (h : InBalls γ r cs s t) (hnear : Near γ η s t u v δ) :
    InBalls η (r+δ) cs u v := by
  obtain ⟨f,hc,hm,rfl,rfl,hd⟩ := hnear
  exact h.move f hc hm hd

theorem near_ball {c : Space} (hg : MapsTo γ (Icc s t) (Metric.ball c r))
    (he : MapsTo η (Icc u v) (Metric.ball c δ)) (hst : s < t) (huv : u < v)
    (hsmall : r+δ ≤ ε) : Near γ η s t u v ε := by
  let k := (v-u)/(t-s)
  let f := fun q : ℝ => u+k*(q-s)
  have hk : 0 < k := div_pos (sub_pos.mpr huv) (sub_pos.mpr hst)
  have hf : StrictMono f := by
    intro p q hpq
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hpq s) hk) _
  have hf₀ : f s = u := by simp [f]
  have hf₁ : f t = v := by simp [f,k,(sub_pos.mpr hst).ne']
  have hfc : Continuous f := continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  refine ⟨f,hfc.continuousOn,hf.strictMonoOn _,hf₀,hf₁,fun q hq => ?_⟩
  have hm : f q ∈ Icc u v := ⟨hf₀ ▸ hf.monotone hq.1,hf₁ ▸ hf.monotone hq.2⟩
  have hγ : dist (γ q) c < r := hg hq
  have hη : dist (η (f q)) c < δ := he hm
  linarith [dist_triangle (η (f q)) c (γ q),dist_comm c (γ q)]

theorem Near.join {p q : ℝ} (h : Near γ η s p u q ε) (k : Near γ η p t q v ε)
    (hs : s ≤ p) (ht : p ≤ t) : Near γ η s t u v ε := by
  obtain ⟨f,hfc,hfm,hf₀,hf₁,hf⟩ := h
  obtain ⟨g,hgc,hgm,hg₀,hg₁,hg⟩ := k
  let w := fun x => if x ≤ p then f x else g x
  have hl {x} (hx : x ≤ p) : w x = f x := ite_eq_left hx
  have hr {x} (hx : p ≤ x) : w x = g x := by
    rcases hx.eq_or_lt with rfl | hh
    · rw [hl le_rfl,hf₁,hg₀]
    exact ite_eq_right hh.not_ge
  have hc : ContinuousOn w (Icc s t) := by
    rw [← Icc_union_Icc_eq_Icc hs ht]
    exact (hfc.congr (fun _ hx => hl hx.2)).union_of_isClosed
      (hgc.congr (fun _ hx => hr hx.1)) isClosed_Icc isClosed_Icc
  have hm : StrictMonoOn w (Icc s t) := by
    intro x hx y hy hxy
    rcases le_or_gt y p with hh | hpy
    · rw [hl (hxy.le.trans hh),hl hh]
      exact hfm ⟨hx.1,hxy.le.trans hh⟩ ⟨hy.1,hh⟩ hxy
    rcases le_or_gt p x with hh | hxp
    · rw [hr hh,hr hpy.le]
      exact hgm ⟨hh,hx.2⟩ ⟨hpy.le,hy.2⟩ hxy
    rw [hl hxp.le,hr hpy.le]
    exact (hfm ⟨hx.1,hxp.le⟩ ⟨hs,le_rfl⟩ hxp).trans
      ((hf₁.trans hg₀.symm).trans_lt (hgm ⟨le_rfl,ht⟩ ⟨hpy.le,hy.2⟩ hpy))
  refine ⟨w,hc,hm,(hl hs).trans hf₀,(hr ht).trans hg₁,fun x hx => ?_⟩
  rcases le_total x p with hh | hh
  · rw [hl hh]; exact hf x ⟨hx.1,hh⟩
  rw [hr hh]; exact hg x ⟨hh,hx.2⟩

theorem InBalls.matching (h : InBalls γ r cs s t) (k : InBalls η δ cs u v)
    (hne : cs ≠ []) (hsmall : r+δ ≤ ε) : Near γ η s t u v ε := by
  induction cs generalizing s u with
  | nil => exact (hne rfl).elim
  | cons c cs ih =>
    obtain ⟨p,hp,hg,h'⟩ := h
    obtain ⟨q,hq,he,k'⟩ := k
    have h₀ := near_ball hg he hp hq hsmall
    by_cases hn : cs = []
    · subst cs
      change p = t at h'
      change q = v at k'
      rwa [h',k'] at h₀
    exact h₀.join (ih h' k' hn) hp.le h'.le

end Speissegger.Sphere.Itinerary

