module

public import Speissegger.SphereCycles.Grid
public import Speissegger.Cycles.Circuit

@[expose] public section

/-!
# Empty planar interior of spherical paths and periodic orbits

For definable paths the argument extends COne.Spherical.misses_point
to every open rectangle. For orbits we use differentiability in physical
time, without assuming a definable parametrization.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge DulacOmin MeasureTheory
namespace Speissegger.SphereCycles
open Sphere COne

set_option autoImplicit false

variable {L : Set Atom} {D : Set ℝ} {γ : ℝ → Space}
  {X : Space → Space} {C S : Set Space}

def Thin (S : Set Space) := interior (embed ⁻¹' S) = ∅

theorem Thin.miss (h : Thin S) : ∃ n ∈ globe, pole n ∉ S := by
  by_contra! hn
  have he : embed ⁻¹' S = univ := eq_univ_of_forall fun z => by
    obtain ⟨n,hg,hh⟩ := exists_frame (embed_mem z)
    change embed z ∈ S
    exact hh ▸ hn n hg
  change interior (embed ⁻¹' S) = ∅ at h
  rw [he,interior_univ] at h
  exact Set.univ_nonempty.ne_empty h

theorem Thin.union (h : Thin C) (hc : IsClosed C) (hs : Thin S) : Thin (C ∪ S) := by
  have hp : Continuous embed := continuous_iff_continuousAt.mpr fun _ =>
    (analytic_embed analyticAt_id).continuousAt
  rw [Thin,preimage_union,interior_union_isClosed_of_interior_empty (hc.preimage hp) hs]
  exact h

theorem orbit_thin (h : IsPeriodicOrbit X C) (hs : C ⊆ globe) : Thin C := by
  obtain ⟨γ,hγ,_,_,rfl⟩ := h
  let D := {t | γ t ≠ north}
  let f := project ∘ γ
  have hf : volume (f '' D) = 0 :=
    planar_curve_null fun t ht => (project_deriv (hγ t) (hs (mem_range_self t)) ht).differentiableAt
  have hi : embed ⁻¹' range γ ⊆ f '' D := by
    rintro z ⟨t,ht⟩
    exact ⟨t,fun hn => embed_ne z (ht.symm.trans hn),by simp only [f,Function.comp_apply,ht,project_embed]⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  exact (isOpen_interior.measure_pos volume ⟨z,hz⟩).ne' (measure_mono_null (interior_subset.trans hi) hf)

theorem curve_thin (h : Tests L) (hγ : DefMap L D γ) : Thin (γ '' D) := by
  let S := {w : ℝ × Plane | ∃ y : ℝ, w.2.2 ∈ D ∧ γ w.2.2 = embed (w.2.1,y)}
  have hd : Definable L S := by
    let p := DefMap.var (T := L) (X := (ℝ × Plane) × ℝ)
    exact ((p.fst.snd.snd.pair (embed_definable (p.fst.snd.fst.pair p.snd))).test hγ.graph).ex
  have hi : interior (sliceAt S 0) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,t⟩ hw
    have hs := (show ContinuousAt (fun z : ℝ => (z,t)) x from
      continuousAt_id.prodMk continuousAt_const).tendsto.eventually (mem_interior_iff_mem_nhds.mp hw)
    obtain ⟨a,b,hx,ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
    obtain ⟨z,hz,hz'⟩ := exists_between hx.2
    obtain ⟨u,_,hu⟩ := ht hx
    obtain ⟨v,_,hv⟩ := ht ⟨hx.1.trans hz,hz'⟩
    have he : (x,u) = (z,v) := by
      rw [← project_embed (x,u),← project_embed (z,v),← hu,← hv]
    exact hz.ne (congrArg Prod.fst he)
  have ht := towers_finite h hd 0 hi
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨a,b⟩ hm
  have ho : ∀ᶠ x in 𝓝 a, (x,b) ∈ interior (embed ⁻¹' (γ '' D)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (isOpen_interior.mem_nhds hm)
  obtain ⟨l,r,hl,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp ho
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ Ioo l r, x ∉ sliceAt (towers S) 0 :=
    not_subset.mp (fun hs => Ioo_infinite (hl.1.trans hl.2) (ht.subset hs))
  have hp : ∀ᶠ y in 𝓝 b, embed (x,y) ∈ γ '' D :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually (mem_interior_iff_mem_nhds.mp (hr hx))
  obtain ⟨p,q,hp,hq⟩ := mem_nhds_iff_exists_Ioo_subset.mp hp
  let F := sliceAt (heights (ground S)) (0,x)
  have hf : F.Finite := ground_finite h hd _
  have he : Ioo p q ⊆ (fun t => (project (γ t)).2) '' F := by
    intro y hy
    obtain ⟨t,hm,hγ'⟩ := hq hy
    exact ⟨t,⟨⟨y,hm,hγ'⟩,hx'⟩,by simp only [hγ',project_embed]⟩
  exact Ioo_infinite (hp.1.trans hp.2) ((hf.image _).subset he)

end Speissegger.SphereCycles
