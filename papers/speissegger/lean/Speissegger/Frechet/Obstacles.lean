module

public import Speissegger.Frechet.Envelope

@[expose] public section

/-!
# A finite-parameter test for avoiding obstacles by an increasing graph

The obstacles lie in the unit square. A positive vertical shift
towards the desired graph makes the weak cone inequalities strict
at every obstacle. We keep the two endpoint anchors fixed.
-/

noncomputable section
open Set Filter Topology
namespace Speissegger.Frechet

structure Thread (S : Set Pair) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f I
  inc : StrictMonoOn f I
  initial : f 0 = 0
  final : f 1 = 1
  avoids : ∀ x ∈ I, (x,f x) ∉ S

def shift (a : Pair) (d : ℝ) := (a.1,a.2+d)

def pinned (S : Set Pair) (d : ℝ) := anchors ∪ (fun a => shift a d) '' S

def Fits (L U : Set Pair) : Prop :=
  ∃ d l M : ℝ, 0 < d ∧ Slopes l M ∧ Compatible (pinned L d) (pinned U (-d)) l M

theorem Fits.thread {L U S : Set Pair} (h : Fits L U) (hS : S ⊆ L ∪ U) :
    ∃ f, Thread S f := by
  obtain ⟨d,l,M,hd,hL,hc⟩ := h
  have h : Feasible (pinned L d) (pinned U (-d)) l M :=
    ⟨subset_union_left,subset_union_left,hL,hc⟩
  let f := envelope (pinned L d) l M
  refine ⟨f,h.continuous,h.increasing,h.at_anchor (a := (0,0)) (by simp [anchors]) ⟨le_rfl,zero_le_one⟩,
    h.at_anchor (a := (1,1)) (by simp [anchors]) ⟨zero_le_one,le_rfl⟩,?_⟩
  intro x hx he
  rcases hS he with hl | hu
  · have ht := h.at_lower (a := shift (x,f x) d) (.inr ⟨_,hl,rfl⟩) hx
    change f x + d ≤ f x at ht
    linarith
  have ht := h.at_upper (a := shift (x,f x) (-d)) (.inr ⟨_,hu,rfl⟩)
  change f x ≤ f x + -d at ht
  linarith

variable {S : Set Pair} {f : ℝ → ℝ} (h : Thread S f)
namespace Thread
include h

theorem maps : MapsTo f I I := by
  intro x hx
  constructor
  · rw [← h.initial]; exact h.inc.monotoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1
  rw [← h.final]; exact h.inc.monotoneOn hx ⟨zero_le_one,le_rfl⟩ hx.2

theorem uneq {p : Pair} (hp : p ∈ S) (hx : p.1 ∈ I) : p.2 ≠ f p.1 :=
  fun he => h.avoids p.1 hx (by rw [← he]; exact hp)

theorem clearance (hk : IsCompact S) (hs : S ⊆ square) :
    ∃ d > (0:ℝ), ∀ p ∈ S, 3*d ≤ |p.2 - f p.1| := by
  by_cases hn : S.Nonempty
  swap
  · exact ⟨1,one_pos,fun p hp => (hn ⟨p,hp⟩).elim⟩
  have hv : ContinuousOn (fun p : Pair => |p.2 - f p.1|) S :=
    (continuous_snd.continuousOn.sub (h.cont.comp continuous_fst.continuousOn (fun _ hx => (hs hx).1))).abs
  obtain ⟨a,ha,hm⟩ := hk.exists_isMinOn hn hv
  have hd : 0 < |a.2 - f a.1| := abs_pos.mpr (sub_ne_zero.mpr (h.uneq ha (hs ha).1))
  refine ⟨|a.2 - f a.1|/3,by positivity,fun p hp => ?_⟩
  have hh : |a.2-f a.1| ≤ |p.2-f p.1| := hm hp
  linarith

/-- Approximate the increasing function from below, with uniform
additive error for arbitrary translates of the same two slopes. -/
theorem slopes {d : ℝ} (hd : 0 < d) :
    ∃ l M, Slopes l M ∧ ∀ s ∈ I, ∀ x ∈ I, cone l M x (s,f s) ≤ f x + d := by
  obtain ⟨r,hr,hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cont) d hd
  let l := min d 1
  let M := max (1/r) 1
  have hs : Slopes l M := ⟨lt_min hd one_pos,min_le_right ..,le_max_right ..⟩
  have hM : 0 < M := zero_lt_one.trans_le hs.large
  have hm : 1 ≤ M*r := (div_le_iff₀ hr).mp (le_max_left ..)
  refine ⟨l,M,hs,fun s hs' x hx => ?_⟩
  change f s + min (l*(x-s)) (M*(x-s)) ≤ f x + d
  by_cases hle : s ≤ x
  · have hxy := h.inc.monotoneOn hs' hx hle
    have hdist : x-s ≤ 1 := by linarith [hs'.1,hx.2]
    have hval : l*(x-s) ≤ d := (mul_le_of_le_one_right hs.positive.le hdist).trans (min_le_left ..)
    linarith [min_le_left (l*(x-s)) (M*(x-s))]
  have hneg : x-s ≤ 0 := sub_nonpos.mpr (le_of_not_ge hle)
  by_cases hclose : s-x < r
  · have hv := hnear s hs' x hx (by rw [Real.dist_eq,abs_of_nonneg (by linarith)]; exact hclose)
    rw [Real.dist_eq,abs_lt] at hv
    linarith [mul_nonpos_of_nonneg_of_nonpos hM.le hneg, min_le_right (l*(x-s)) (M*(x-s)),hv.2]
  have hscale := mul_le_mul_of_nonneg_left (le_of_not_gt hclose) hM.le
  linarith [min_le_right (l*(x-s)) (M*(x-s)),(h.maps hs').2,(h.maps hx).1]

theorem anchor {a : Pair} (ha : a ∈ anchors) : a.1 ∈ I ∧ f a.1 = a.2 := by
  rcases ha with rfl | rfl
  · exact ⟨⟨le_rfl,zero_le_one⟩,h.initial⟩
  exact ⟨⟨zero_le_one,le_rfl⟩,h.final⟩

end Thread

theorem Slopes.anchors {l M : ℝ} (h : Slopes l M) : Compatible anchors anchors l M := by
  rintro _ (rfl | rfl) _ (rfl | rfl)
  · simp [cone]
  · simpa [cone] using (min_le_left l M).trans h.small
  · simp only [cone,zero_sub,mul_neg,mul_one]
    linarith [min_le_right (-l) (-M),h.large]
  simp [cone]

theorem Thread.fits (h : Thread S f) (hk : IsCompact S) (hs : S ⊆ square) {L U : Set Pair}
    (hL : ∀ p ∈ L, p ∈ S ∧ p.2 < f p.1) (hU : ∀ p ∈ U, p ∈ S ∧ f p.1 < p.2) :
    Fits L U := by
  obtain ⟨d,hd,hclear⟩ := h.clearance hk hs
  obtain ⟨l,M,hm,hfit⟩ := h.slopes hd
  have low {p : Pair} (hp : p ∈ L) {x : ℝ} (hx : x ∈ I) : cone l M x (shift p d) ≤ f x := by
    obtain ⟨hp,hy⟩ := hL p hp
    have he := hclear p hp
    rw [abs_of_neg (sub_neg.mpr hy)] at he
    have hb := hfit p.1 (hs hp).1 x hx
    simp only [cone,shift] at hb ⊢
    linarith
  have high {p : Pair} (hp : p ∈ U) : f p.1 + d ≤ (shift p (-d)).2 := by
    obtain ⟨hp,hy⟩ := hU p hp
    have he := hclear p hp
    rw [abs_of_pos (sub_pos.mpr hy)] at he
    unfold shift
    linarith
  refine ⟨d,l,M,hd,hm,?_⟩
  rintro a (ha | ⟨p,hp,rfl⟩) b (hb | ⟨q,hq,rfl⟩)
  · exact hm.anchors _ ha _ hb
  · have hh := hfit a.1 (h.anchor ha).1 q.1 (hs (hU _ hq).1).1
    rw [(h.anchor ha).2] at hh
    exact hh.trans (high hq)
  · exact (low hp (h.anchor hb).1).trans_eq (h.anchor hb).2
  exact (low hp (hs (hU _ hq).1).1).trans ((le_add_of_nonneg_right hd.le).trans (high hq))

end Speissegger.Frechet
