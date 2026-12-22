module

public import Speissegger.Correspondence.Pole
public import Speissegger.ItineraryBalls

@[expose] public section

/-!
# Choosing a pole for a preconnected section

If some point outside the arc lies outside the section, it is a
suitable pole. Otherwise the complement of the arc is a nonempty
relatively open subset of the section. Removing a point of that
open set preserves preconnectedness by a punctured disk argument.
This also covers dense sections, with no local assumptions on their
boundaries.
-/

noncomputable section
open Set Topology Filter Dulac

namespace Speissegger.Sphere

set_option autoImplicit false

theorem preconnected_delete {X : Type} [TopologicalSpace X] [T1Space X]
    {W D O : Set X} {p : X} (hw : IsPreconnected W) (ho : IsOpen O) (hp : p ∈ O)
    (hd : IsPreconnected D) (hdw : D ⊆ W \ {p}) (hod : O ∩ (W \ {p}) ⊆ D) :
    IsPreconnected (W \ {p}) := by
  intro U V hu hv hcov h₁ h₂
  by_contra hn
  have hside (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
      (hcov : W \ {p} ⊆ U ∪ V) (h₁ : ((W \ {p}) ∩ U).Nonempty)
      (h₂ : ((W \ {p}) ∩ V).Nonempty) (hn : ¬((W \ {p}) ∩ (U ∩ V)).Nonempty) :
      (D ∩ V).Nonempty := by
    have hs : W ⊆ (U ∪ O) ∪ (V \ {p}) := by
      intro z hz
      by_cases he : z = p
      · exact .inl (.inr (he.symm ▸ hp))
      exact (hcov ⟨hz,he⟩).elim (fun h => .inl (.inl h)) (fun h => .inr ⟨h,he⟩)
    obtain ⟨x,⟨hx,_⟩,hx'⟩ := h₁
    obtain ⟨y,⟨hy,hyp⟩,hy'⟩ := h₂
    obtain ⟨z,hz,hU,hV,hzp⟩ := hw _ _ (hu.union ho) (hv.sdiff isClosed_singleton)
      hs ⟨x,hx,.inl hx'⟩ ⟨y,hy,hy',hyp⟩
    rcases hU with h | h
    · exact (hn ⟨z,⟨hz,hzp⟩,h,hV⟩).elim
    exact ⟨z,hod ⟨h,hz,hzp⟩,hV⟩
  have hdv := hside U V hu hv hcov h₁ h₂ hn
  have hdu := hside V U hv hu (by rwa [union_comm]) h₂ h₁ (by rwa [inter_comm V U])
  obtain ⟨z,hz,h⟩ := hd U V hu hv (hdw.trans hcov) hdu hdv
  exact hn ⟨z,hdw hz,h⟩

theorem punctured_disk (z : Plane) (r : ℝ) : IsPreconnected (Metric.ball z r \ {z}) := by
  let f := fun w : ℝ × Plane => z + w.1 • w.2
  have hf : Continuous f := continuous_const.add (continuous_fst.smul continuous_snd)
  have hc : IsPreconnected (Metric.sphere (0:Plane) 1) := by
    apply isPreconnected_sphere
    simp [Plane]
    norm_num
  have he : Metric.ball z r \ {z} = f '' (Ioo 0 r ×ˢ Metric.sphere (0:Plane) 1) := by
    ext x
    constructor
    · rintro ⟨hx,hne⟩
      have hpos : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hlt : ‖x-z‖ < r := by simpa only [Metric.mem_ball,dist_eq_norm] using hx
      refine ⟨(‖x-z‖,‖x-z‖⁻¹ • (x-z)),⟨⟨hpos,hlt⟩,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      simp [f,smul_inv_smul₀ hpos.ne']
    rintro ⟨⟨t,w⟩,⟨⟨ht,htr⟩,hw⟩,rfl⟩
    have he : dist (f (t,w)) z = t := by
      change dist (z+t • w) z = t
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
        mem_sphere_zero_iff_norm.mp hw,mul_one]
    exact ⟨Metric.mem_ball.mpr (he.symm ▸ htr),dist_pos.mp (he.symm ▸ ht)⟩
  rw [he]
  exact (isPreconnected_Ioo.prod hc).image _ hf.continuousOn

theorem delete_interior {W U : Set Space} {p : Space} (hw : IsPreconnected W) (hs : W ⊆ globe)
    (hu : IsOpen U) (hp : p ∈ U ∩ globe) (hsub : U ∩ globe ⊆ W) :
    IsPreconnected (W \ {p}) := by
  obtain ⟨n,hn,hp'⟩ := exists_visible hp.2
  let z := read n p
  have hc : Continuous (paint n) := continuous_iff_continuousAt.mpr fun _ =>
    (analytic_reflect analyticAt_const (analytic_embed analyticAt_id)).continuousAt
  have hz : paint n z = p := paint_read hn hp'
  have hU : paint n ⁻¹' U ∈ 𝓝 z := (hu.preimage hc).mem_nhds (show paint n z ∈ U by rw [hz]; exact hp.1)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  let D := paint n '' (Metric.ball z r \ {z})
  have hD : IsPreconnected D := (punctured_disk z r).image _ hc.continuousOn
  have hDW : D ⊆ W \ {p} := by
    rintro x ⟨y,⟨hy,hne⟩,rfl⟩
    refine ⟨hsub ⟨hball hy,(paint_visible hn y).1⟩,fun he => hne ?_⟩
    change y = z
    rw [← read_paint hn y,show paint n y = p from he]
  have hk : {w | read n w ∈ Metric.ball z r} ∈ 𝓝 p :=
    (read_continuousAt hn hp') (Metric.ball_mem_nhds z hr)
  have hu' : ({pole n}ᶜ : Set Space) ∈ 𝓝 p := isOpen_compl_singleton.mem_nhds hp'.2
  obtain ⟨O,hO,ho,hpo⟩ := mem_nhds_iff.mp (inter_mem hk hu')
  apply preconnected_delete hw ho hpo hD hDW
  rintro w ⟨hwo,hww,hwne⟩
  obtain ⟨hw',hne⟩ := hO hwo
  have heq := paint_read hn ⟨hs hww,hne⟩
  refine ⟨read n w,⟨hw',fun he => hwne ?_⟩,heq⟩
  exact heq.symm.trans ((congrArg (paint n) he).trans hz)

theorem Segment.good_frame {X : Space → Space} {W H : Set Space} {γ : ℝ → Space} {s t : ℝ}
    (h : Segment X H γ s t) (hw : IsPreconnected W) (hs : W ⊆ globe) :
    ∃ n ∈ globe, pole n ∉ γ '' Icc s t ∧ IsPreconnected (paint n ⁻¹' W) := by
  let C := γ '' Icc s t
  have hc : IsClosed C := (isCompact_Icc.image_of_continuousOn
    (show ContinuousOn γ (Icc s t) from fun u hu =>
      (h.deriv u hu).continuousAt.continuousWithinAt)).isClosed
  have hp : ∃ p ∈ globe, p ∉ C ∧ IsPreconnected (W \ {p}) := by
    by_cases he : Cᶜ ∩ globe ⊆ W
    · obtain ⟨p,hp,_,hmiss⟩ := h.misses (W := ∅) isClosed_empty (fun hy => hy north_mem)
      exact ⟨p,hp,hmiss,delete_interior hw hs hc.isOpen_compl ⟨hmiss,hp⟩ he⟩
    obtain ⟨p,⟨hp,hpg⟩,hne⟩ := not_subset.mp he
    have heq : W \ {p} = W := by
      exact Subset.antisymm sdiff_subset (fun z hz => ⟨hz,fun h => hne ((show z=p from h) ▸ hz)⟩)
    exact ⟨p,hpg,hp,by rwa [heq]⟩
  obtain ⟨p,hp,hmiss,hconn⟩ := hp
  obtain ⟨n,hn,rfl⟩ := exists_frame hp
  have he : paint n ⁻¹' W = paint n ⁻¹' (W \ {pole n}) := by
    ext z
    exact ⟨fun hz => ⟨hz,(paint_visible hn z).2⟩,And.left⟩
  refine ⟨n,hn,hmiss,?_⟩
  rw [he]
  exact preconnected_visible hn hconn (fun _ hz => ⟨hs hz.1,hz.2⟩)

end Speissegger.Sphere
