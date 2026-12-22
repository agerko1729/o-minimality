module

public import Speissegger.Correspondence.Leaf

/-! # Uniqueness up to the first exit from the allowed interiors -/

@[expose] public section
noncomputable section

open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H J : Set Space} {x y z : Space}


theorem Passage.congr (h : Passage X H x y) (he : EqOn X Y globe) : Passage Y H x y := by
  obtain ⟨hx,hy,hx',hy',a,b,γ,hne,hd,hl,hr⟩ := h
  refine ⟨hx,hy,he hx ▸ hx',he hy ▸ hy',a,b,γ,hne,?_,hl,hr⟩
  intro u hu
  have hh := hd u hu
  rw [← he hh.2.2.2]
  exact hh

lemma Segment.overlap {γ η : ℝ → Space} {s t r : ℝ} (h : Segment X H γ 0 s) (g : Segment X J η 0 t)
    (ha : AnalyticOnNhd ℝ X globe) (he : γ 0 = η 0) (hr : 0 ≤ r) (hs : r ≤ s) (ht : r ≤ t) :
    γ r = η r := by
  let F := fun p : ℝ × Space => X p.2
  have hl {L : Set Space} {f : ℝ → Space} {u : ℝ} (h : Segment X L f 0 u) (hr : r ≤ u) :
      ∀ v ∈ Icc 0 r, GermFlow.Solution F 0 f v := by
    intro v hv
    have h' := Icc_subset_Icc_right hr hv
    exact ⟨h.deriv _ h',(ha _ (h.surface h')).comp_of_eq analyticAt_snd rfl⟩
  exact GermFlow.Solution.unique (hl h hs) (hl g ht) he (right_mem_Icc.mpr hr)

theorem Travel.unique (h : Travel X H x y) (g : Travel X J x z) (ha : AnalyticOnNhd ℝ X globe)
    (hy : y ∉ J) (hz : z ∉ H) : y = z := by
  obtain ⟨s,γ,h,h₀,rfl⟩ := h
  obtain ⟨t,η,g,h₁,rfl⟩ := g
  have he := h₀.trans h₁.symm
  rcases lt_trichotomy s t with hh | rfl | hh
  · rw [h.overlap g ha he h.lt.le le_rfl hh.le] at hy
    exact (hy (g.inside _ ⟨h.lt,hh⟩)).elim
  · exact h.overlap g ha he h.lt.le le_rfl le_rfl
  rw [g.overlap h ha he.symm g.lt.le le_rfl hh.le] at hz
  exact (hz (h.inside _ ⟨g.lt,hh⟩)).elim

theorem Passage.unique (h : Passage X H x y) (g : Passage X J x z)
    (ha : AnalyticOnNhd ℝ X globe) (hy : y ∉ J) (hz : z ∉ H) : y = z :=
  (h.travel (ha _ h.1).continuousAt (ha _ h.2.1).continuousAt).unique
    (g.travel (ha _ g.1).continuousAt (ha _ g.2.1).continuousAt) ha hy hz

end Speissegger.Sphere
