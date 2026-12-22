module

public import Speissegger.Frechet.Interval
public import Speissegger.Frechet.Gauge

@[expose] public section

/-! # Moving and cutting the two parameters of an oriented matching -/

noncomputable section
open Set
namespace Speissegger.Frechet

variable {M : Gauge} {γ η ν : ℝ → Pair} {s t u v p q ε δ : ℝ} {f g : ℝ → ℝ}

/-- An increasing homeomorphism between the two parameter intervals
which keeps the distance strictly below the specified tolerance. -/
def Close (M : Gauge) (γ η : ℝ → Pair) (s t u v ε : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f (Icc s t) ∧ StrictMonoOn f (Icc s t) ∧ f s = u ∧ f t = v ∧
    ∀ q ∈ Icc s t, dist (M.φ (η (f q))) (M.φ (γ q)) < ε

theorem close_change (hf : Change f 0 1 s t) (hg : Change g 0 1 u v) :
    Near (M.φ ∘ γ ∘ f) (M.φ ∘ η ∘ g) ε ↔ Close M γ η s t u v ε := by
  constructor
  · rintro ⟨k,hc,hi,h₀,h₁,hd⟩
    obtain ⟨v,hv,_,hr⟩ := hf.inverse
    have hk : Change k 0 1 0 1 := ⟨zero_lt_one,hc,hi,h₀,h₁⟩
    have hh := (hv.compose hk).compose hg
    refine ⟨_,hh.cont,hh.inc,hh.start,hh.stop,fun x hx => ?_⟩
    simpa only [Function.comp_apply,hr x hx] using hd (v x) (hv.maps hx)
  rintro ⟨k,hc,hi,h₀,h₁,hd⟩
  obtain ⟨w,hw,_,hr⟩ := hg.inverse
  have hk : Change k s t u v := ⟨hf.lt',hc,hi,h₀,h₁⟩
  have hh := (hf.compose hk).compose hw
  refine ⟨_,hh.cont,hh.inc,hh.start,hh.stop,fun x hx => ?_⟩
  simpa only [Function.comp_apply,hr _ (hk.maps (hf.maps hx))] using hd _ (hf.maps hx)

theorem Close.join {p q : ℝ} (h : Close M γ η s p u q ε) (k : Close M γ η p t q v ε)
    (hs : s ≤ p) (ht : p ≤ t) : Close M γ η s t u v ε := by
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

theorem Near.congr {Y : Type} [PseudoMetricSpace Y] {γ η ν : ℝ → Y} (h : Near γ η ε)
    (he : EqOn ν η I) : Near γ ν ε := by
  obtain ⟨f,hc,hm,h₀,h₁,hd⟩ := h
  have hf : Change f 0 1 0 1 := ⟨zero_lt_one,hc,hm,h₀,h₁⟩
  exact ⟨f,hc,hm,h₀,h₁,fun _ hx => by rw [he (hf.maps hx)]; exact hd _ hx⟩

theorem relax (h : Close M γ η s t u v ε) (he : ε ≤ δ) : Close M γ η s t u v δ := by
  obtain ⟨f,hc,hm,h₀,h₁,hd⟩ := h
  exact ⟨f,hc,hm,h₀,h₁,fun z hz => (hd z hz).trans_le he⟩

theorem translate (h : Close M γ η s t u v ε) (hst : s < t) (c : ℝ)
    (he : ∀ q ∈ Icc u v, ν (c+q) = η q) : Close M γ ν s t (c+u) (c+v) ε := by
  obtain ⟨f,hc,hm,h₀,h₁,hd⟩ := h
  have hf : Change f s t u v := ⟨hst,hc,hm,h₀,h₁⟩
  refine ⟨fun z => c+f z,continuousOn_const.add hc,?_,congrArg (c+·) h₀,congrArg (c+·) h₁,?_⟩
  · intro z hz w hw hzw
    exact add_lt_add_right (hm hz hw hzw) c
  intro z hz
  change dist (M.φ (ν (c+f z))) (M.φ (γ z)) < ε
  rw [he _ (hf.maps hz)]
  exact hd z hz

theorem join (h : Close M γ η s p 0 u ε) (k : Close M γ ν p t 0 v ε)
    (hp : p ∈ Ioo s t) {w : ℝ → Pair} (hl : ∀ q ∈ Icc 0 u, w q = η q)
    (hr : ∀ q ∈ Icc 0 v, w (u+q) = ν q) : Close M γ w s t 0 (u+v) ε := by
  have h₀ := translate h hp.1 0 (ν := w) (by simpa only [zero_add] using hl)
  have h₁ := translate k hp.2 u hr
  simp only [zero_add] at h₀
  simp only [add_zero] at h₁
  exact h₀.join h₁ hp.1.le hp.2.le

theorem split_near (h : Close M γ η s t u v ε) (hst : s < t) (hq : q ∈ Ioo u v) :
    ∃ p ∈ Ioo s t, Close M γ η s p u q ε ∧ Close M γ η p t q v ε := by
  obtain ⟨f,hc,hm,h₀,h₁,hd⟩ := h
  have hf : Change f s t u v := ⟨hst,hc,hm,h₀,h₁⟩
  obtain ⟨g,hg,_,he⟩ := hf.inverse
  have hp := hg.interior hq
  have hl : Icc s (g q) ⊆ Icc s t := Icc_subset_Icc_right hp.2.le
  have hr : Icc (g q) t ⊆ Icc s t := Icc_subset_Icc_left hp.1.le
  have he' := he _ (Ioo_subset_Icc_self hq)
  exact ⟨g q,hp,⟨f,hc.mono hl,hm.mono hl,h₀,he',fun _ hx => hd _ (hl hx)⟩,
    ⟨f,hc.mono hr,hm.mono hr,he',h₁,fun _ hx => hd _ (hr hx)⟩⟩

end Speissegger.Frechet
