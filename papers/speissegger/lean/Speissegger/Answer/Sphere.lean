module

public import Speissegger.Answer.Language
public import Speissegger.Correspondence

/-! # Connecting the geometric velocity and open trajectory predicates -/

@[expose] public section
noncomputable section
open Set Filter Function Topology Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Question


variable {n : Space} {X : Space → Space} {W : Set Space} {C : Set (Set Space)}

theorem chartVelocity_eq (hn : n ∈ sphere) (X : Space → Space) :
    chartVelocity n X = Sphere.chartField n X := by
  funext z
  let p := Sphere.paint n z
  have hv : p ∈ Sphere.visible n := Sphere.paint_visible hn z
  let γ := fun t : ℝ => t • X p + p
  have he : γ 0 = p := by simp [γ]
  have hd : HasDerivAt γ (X (γ 0)) 0 := by
    rw [he]
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (X p)).add_const p
  have hr := (Sphere.analytic_read hn (he.symm ▸ hv)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := hr.unique (Sphere.read_deriv hn hd (he.symm ▸ hv))
  rw [he,show Sphere.read n p = z from Sphere.read_paint hn z] at hh
  exact hh

theorem AnalyticField.intrinsic (h : AnalyticField X) : Sphere.AnalyticField X := by
  refine ⟨h.1,fun p hp => ?_⟩
  obtain ⟨n,hn,hp',h⟩ := h.2 p hp
  rw [chartVelocity_eq hn] at h
  exact ⟨n,hn,⟨hp,hp'⟩,h⟩

theorem fields_definable (k : ℕ) (S : Set (Fin k → ℝ)) (h : S ∈ fields k) :
    Definable sourceAtoms S := by
  obtain ⟨X,hX,⟨e,rfl⟩ | ⟨n,hn,e,rfl⟩⟩ := h
  · exact hX.intrinsic.definable.graph.pull e
  rw [chartVelocity_eq hn]
  exact (hX.intrinsic.chart_definable hn).graph.pull e

theorem input_interpretation : Interprets sourceAtoms inputLanguage :=
  interprets (fun _ h => h.elim) fields_definable

theorem Described.definable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (h : Described S) : Definable sourceAtoms S := by
  obtain ⟨_,T,e,ht,rfl⟩ := h
  exact (input_interpretation.definable ht).image e

theorem Region.definable {H : Set Space} (h : Region H) : Definable sourceAtoms H := by
  induction h with
  | ambient h => exact h.definable
  | chart _ h =>
    exact ((Sphere.paint_definable (DefMap.const _) DefMap.var).restrict h.definable (subset_univ _)).image
  | point p =>
    have h := ((DefMap.var (T := sourceAtoms) (X := Space)).sub (DefMap.const p)).test .origin
    simpa only [id_eq,mem_singleton_iff,sub_eq_zero,ofPred_eq_eq_singleton] using h
  | empty => exact .empty
  | union _ _ ha hb => exact ha.union hb

theorem Sections.intrinsic (h : Sections W C) : Sphere.Sections W C := by
  obtain ⟨hw,hs,hc,hH,hd⟩ := h
  exact ⟨hw.definable,hs,hc,fun H h => ⟨(hH H h).1,(hH H h).2.1.definable,(hH H h).2.2⟩,hd⟩

theorem forward_eq (h : AnalyticField X) (hc : Sections W C) :
    forwardGraph X W C = graph univ (Sphere.forward X W C) := by
  ext ⟨x,y⟩
  change next X W C x y ∨ ((¬∃ z, next X W C x z) ∧ y = 0) ↔
    x ∈ univ ∧ Sphere.forward X W C x = y
  constructor
  · rintro (hy | ⟨hn,rfl⟩)
    · exact ⟨mem_univ _,hc.intrinsic.forward_eq h.intrinsic hy⟩
    exact ⟨mem_univ _,Sphere.forward_default hn⟩
  rintro ⟨_,rfl⟩
  by_cases hv : ∃ y, next X W C x y
  · obtain ⟨y,hy⟩ := hv
    left
    rwa [hc.intrinsic.forward_eq h.intrinsic hy]
  exact .inr ⟨hv,Sphere.forward_default hv⟩

theorem forward_unique (h : AnalyticField X) (hc : Sections W C) (x : Space) :
    ∃! y, (x,y) ∈ forwardGraph X W C := by
  rw [forward_eq h hc]
  exact ⟨Sphere.forward X W C x,⟨mem_univ _,rfl⟩,fun _ h => h.2.symm⟩

theorem forward_definable (h : AnalyticField X) (hc : Sections W C) :
    Definable sourceAtoms (forwardGraph X W C) := by
  rw [forward_eq h hc]
  exact (hc.intrinsic.progression h.intrinsic).graph

theorem Correspondence.definable {f : ℝ → ℝ} (h : Correspondence f) :
    ∃ δ > 0, DefMap sourceAtoms (Ioo 0 δ) f := by
  obtain ⟨X,W,C,ξ,η,b,hX,hC,h⟩ := h
  exact Sphere.Correspondence.definable ⟨X,W,C,ξ,η,b,hX.intrinsic,hC.intrinsic,h⟩

end Speissegger.Question
