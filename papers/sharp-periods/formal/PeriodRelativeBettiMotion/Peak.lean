module

public import PeriodRelativeBettiMotion.Continuity
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Continuous maxima on moving finite sets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter
open scoped Topology Classical

variable {B X Y : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

theorem Tracks.prod {A : B → Finset X} {D : B → Finset Y} (ha : Tracks A) (hd : Tracks D) :
    Tracks (fun b => A b ×ˢ D b) where
  upper b P e := by
    have hh : ∀ᶠ c in 𝓝 b, ∀ x ∈ A c, ∀ y ∈ D c, P (x,y) := by
      apply ha.every
      intro x hx
      apply (hd.comp (continuous_fst : Continuous (Prod.fst : B × X → B))).every
      intro y hy
      have hv := e (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
      exact ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousAt.eventually hv
    exact hh.mono fun _ hc z hz => hc z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
  lower b z hz P e := by
    obtain ⟨u,hu,v,hv,he⟩ := mem_nhds_prod_iff.mp e
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    filter_upwards [ha.lower _ _ h₁ (· ∈ u) hu,hd.lower _ _ h₂ (· ∈ v) hv] with _ hx hy
    obtain ⟨x,hx,hux⟩ := hx
    obtain ⟨y,hy,hvy⟩ := hy
    exact ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,he ⟨hux,hvy⟩⟩

section

variable {ι : Type} (S : Finset ι) (f : ι → ℝ)

def peak := (insert 0 (S.image f)).max' (Finset.insert_nonempty _ _)

theorem peak_nonneg : 0 ≤ peak S f := Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem le_peak {x : ι} (hx : x ∈ S) : f x ≤ peak S f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))

theorem peak_attains : peak S f = 0 ∨ ∃ x ∈ S, f x = peak S f := by
  have h : peak S f ∈ insert 0 (S.image f) := Finset.max'_mem _ _
  simpa only [Finset.mem_insert,Finset.mem_image] using h

theorem peak_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, f x ≤ r) : peak S f ≤ r := by
  rcases peak_attains S f with he | ⟨x,hx,eq⟩
  · exact he.le.trans hr
  · exact eq.ge.trans (h x hx)

theorem peak_diff (g : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, |f x - g x| ≤ r) :
    |peak S f - peak S g| ≤ r := by
  have h₁ : peak S f ≤ peak S g + r := peak_le _ _ (add_nonneg (peak_nonneg _ _) hr) (fun x hx => by
    linarith [(abs_le.mp (h x hx)).2,le_peak S g hx])
  have h₂ : peak S g ≤ peak S f + r := peak_le _ _ (add_nonneg (peak_nonneg _ _) hr) (fun x hx => by
    linarith [(abs_le.mp (h x hx)).1,le_peak S f hx])
  rw [abs_le]
  constructor <;> linarith

end

theorem Tracks.peak_continuous {A : B → Finset X} (h : Tracks A) {f : B × X → ℝ} (hf : Continuous f) :
    Continuous (fun b => peak (A b) (fun x => f (b,x))) := by
  rw [continuous_iff_continuousAt]
  intro b
  apply tendsto_order.mpr
  constructor
  · intro r hr
    rcases peak_attains (A b) (fun x => f (b,x)) with he | ⟨x,hx,eq⟩
    · exact .of_forall fun c => (hr.trans_eq he).trans_le (peak_nonneg _ _)
    have hh := h.some (P := fun c y => r < f (c,y)) hx
      (hf.continuousAt.eventually (lt_mem_nhds (hr.trans_eq eq.symm)))
    exact hh.mono fun c ⟨_,hy,e⟩ => e.trans_le (le_peak (A c) (fun x => f (c,x)) hy)
  · intro r hr
    have hp := (peak_nonneg (A b) _).trans_lt hr
    have hh := h.every (b := b) (P := fun c y => f (c,y) < r) fun x hx =>
      hf.continuousAt.eventually (gt_mem_nhds ((le_peak _ _ hx).trans_lt hr))
    filter_upwards [hh] with c hc
    rcases peak_attains (A c) (fun x => f (c,x)) with he | ⟨x,hx,eq⟩
    · exact he.trans_lt hp
    · exact eq.symm.trans_lt (hc _ hx)

end SharpPeriods.RelativeBetti.Motion
