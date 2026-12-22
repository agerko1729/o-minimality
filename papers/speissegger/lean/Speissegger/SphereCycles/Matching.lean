module

public import Speissegger.SphereCycles.Gauge

@[expose] public section

/-! # Comparing positive arcs without distorting the tolerance -/

noncomputable section
open Set Filter Topology Dulac
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {M : Gauge} {n : Space} {γ η : ℝ → Space} {ζ : ℝ → Plane} {T e : ℝ}

def Close (M : Gauge) (γ η : ℝ → Space) (T e : ℝ) :=
  ∃ f : ℝ → ℝ, Frechet.Change f 0 1 0 T ∧ ∀ q ∈ Icc 0 1, dist (M.φ (η (f q))) (M.φ (γ q)) < e

theorem close_paint (hn : n ∈ globe) (hv : MapsTo γ (Icc 0 1) (visible n)) :
    Close M γ (paint n ∘ ζ) T e ↔ Frechet.Close (M.chart n hn) (read n ∘ γ) ζ 0 1 0 T e := by
  constructor
  · rintro ⟨f,h,hd⟩
    refine ⟨f,h.cont,h.inc,h.start,h.stop,fun t ht => ?_⟩
    change dist (M.φ (paint n (ζ (f t)))) (M.φ (paint n (read n (γ t)))) < e
    rw [paint_read hn (hv ht)]
    exact hd t ht
  rintro ⟨f,hc,hm,h₀,h₁,hd⟩
  refine ⟨f,⟨zero_lt_one,hc,hm,h₀,h₁⟩,fun t ht => ?_⟩
  have hh := hd t ht
  change dist (M.φ (paint n (ζ (f t)))) (M.φ (paint n (read n (γ t)))) < e at hh
  rwa [paint_read hn (hv ht)] at hh

theorem Close.read (h : Close M γ η T e) (hn : n ∈ globe) (hv : MapsTo γ (Icc 0 1) (visible n))
    (hs : MapsTo η (Icc 0 T) (visible n)) :
    Frechet.Close (M.chart n hn) (Sphere.read n ∘ γ) (Sphere.read n ∘ η) 0 1 0 T e := by
  apply (close_paint hn hv).mp
  obtain ⟨f,h,hd⟩ := h
  refine ⟨f,h,fun t ht => ?_⟩
  simpa only [Function.comp_apply,paint_read hn (hs (h.maps ht))] using hd t ht

theorem measured_distance (hT : 0 < T) (hc : ContinuousOn γ (Icc 0 1)) (hg : MapsTo γ (Icc 0 1) globe)
    (hd : ContinuousOn η (Icc 0 T)) (hs : MapsTo η (Icc 0 T) globe) :
    Close M γ η T e ↔ Frechet.distance (M.φ ∘ γ) (M.φ ∘ η ∘ Frechet.linear 0 T) < e := by
  have hr := Frechet.change_linear hT
  rw [Frechet.distance_lt (M.continuous.comp hc hg)
    (M.continuous.comp (hd.comp hr.cont hr.maps) (hs.comp hr.maps))]
  constructor
  · rintro ⟨f,h,hd⟩
    obtain ⟨g,hg,_,he⟩ := hr.inverse
    have hh := h.compose hg
    refine ⟨_,hh.cont,hh.inc,hh.start,hh.stop,fun t ht => ?_⟩
    simpa only [Function.comp_apply,he _ (h.maps ht)] using hd t ht
  rintro ⟨f,hc,hm,h₀,h₁,hd⟩
  have h : Frechet.Change f 0 1 0 1 := ⟨zero_lt_one,hc,hm,h₀,h₁⟩
  exact ⟨_,h.compose hr,hd⟩

theorem pole_tolerance (hM : M.Compatible) (hn : n ∈ globe) (hc : ContinuousOn γ (Icc 0 1))
    (hv : MapsTo γ (Icc 0 1) (visible n)) :
    ∃ δ > (0:ℝ), ∀ η T e, e ≤ δ → Close M γ η T e → pole n ∉ η '' Icc 0 T := by
  let g := fun t => dist (M.φ (pole n)) (M.φ (γ t))
  have hg : ContinuousOn g (Icc 0 1) := continuous_dist.comp_continuousOn
    (continuousOn_const.prodMk (M.continuous.comp hc (fun _ ht => (hv ht).1)))
  obtain ⟨q,hq,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hg
  have hq' : 0 < dist (pole n) (γ q) := dist_pos.mpr (Ne.symm (hv hq).2)
  obtain ⟨d,hd,hh⟩ := hM (γ q) (hv hq).1 _ hq'
  have hlow : d ≤ g q := le_of_not_gt fun k =>
    lt_irrefl _ (hh (pole n) (reflect_mem hn north_mem) k)
  refine ⟨g q,hd.trans_le hlow,?_⟩
  rintro η T e he ⟨f,hf,hnear⟩ ⟨t,ht,hh⟩
  obtain ⟨u,hu,rfl⟩ := hf.surj ht
  have hp := hnear u hu
  rw [hh] at hp
  exact (hmin hu).not_gt (hp.trans_le he)

end Speissegger.SphereCycles
