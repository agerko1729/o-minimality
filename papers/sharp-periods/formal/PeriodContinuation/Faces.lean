module

public import PeriodCycles.Subdivision
public import PeriodCycles.Retraction
public import PeriodGeometry.Local

@[expose] public section

/-!
# Local paths in arbitrary unions of open faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Filter

open Cycles.Transport.Flags
open scoped Topology Classical

variable {V : Type} [Fintype V] {D : Set (Face V)}

theorem join_faces {x y : unionFaces D}
    (h : support x.val ⊆ support y.val) : Joined x y := by
  have hm (t : unitInterval) : mix t x.val y.val ∈ unionFaces D := by
    by_cases h0 : t = 0
    · simpa only [h0,mix_zero] using x.property
    have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun he => h0 (Subtype.ext he.symm))
    have hs : support (mix t x.val y.val) = support y.val := by
      ext i
      simp only [mem_support]
      by_cases hy : y.val i = 0
      · have hx : x.val i = 0 := by
          by_contra! hn
          exact (mem_support i).mp (h ((mem_support i).mpr hn)) hy
        simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,hy,mul_zero,add_zero]
      · have hpos := mul_pos ht (lt_of_le_of_ne (y.property.1.1 i) (Ne.symm hy))
        have hge := mul_nonneg (sub_nonneg.mpr t.property.2) (x.property.1.1 i)
        exact iff_of_true (ne_of_gt (add_pos_of_nonneg_of_pos hge hpos)) hy
    obtain ⟨F,hF,he⟩ := y.property.2
    exact ⟨mix_mem t x.property.1 y.property.1,F,hF,hs.trans he⟩
  exact ⟨{ toFun := fun t => ⟨_,hm t⟩
           continuous_toFun := (continuous_mix continuous_id continuous_const continuous_const).subtype_mk _
           source' := Subtype.ext (mix_zero _ _)
           target' := Subtype.ext (mix_one _ _) }⟩

theorem local_faces (x : unionFaces D) : ∀ᶠ y in 𝓝 x, Joined x y := by
  have hi (i : V) : ∀ᶠ y in 𝓝 x, x.val i ≠ 0 → y.val i ≠ 0 := by
    by_cases hx : x.val i = 0
    · exact Eventually.of_forall fun _ h => (h hx).elim
    have hc : Continuous (fun y : unionFaces D => y.val i) := (continuous_apply i).comp continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually_ne hx] with y hy _
    exact hy
  filter_upwards [eventually_all.mpr hi] with y hy
  exact join_faces (fun i hm => (mem_support i).mpr (hy i ((mem_support i).mp hm)))

variable {X : Type*} [TopologicalSpace X] {W : Set X}

theorem local_paths (e : ↥(unionFaces D) ≃ₜ W) (x : W) : ∀ᶠ y in 𝓝 x, Joined x y := by
  filter_upwards [e.symm.continuous.continuousAt.eventually (local_faces (e.symm x))] with y hy
  obtain ⟨γ⟩ := hy
  have h : Joined (e (e.symm x)) (e (e.symm y)) := ⟨γ.map e.continuous⟩
  simpa only [Homeomorph.apply_symm_apply] using h

theorem component_paths (e : ↥(unionFaces D) ≃ₜ W) {x y : X} (hx : x ∈ W)
    (hy : y ∈ connectedComponentIn W x) : JoinedIn W x y := by
  have hh : ∀ z ∈ W, ∀ᶠ w in 𝓝[W] z, JoinedIn W z w := by
    intro z hz
    rw [← map_nhds_subtype_val (⟨z,hz⟩ : W)]
    refine eventually_map.mpr ((local_paths e ⟨z,hz⟩).mono ?_)
    rintro w ⟨γ⟩
    exact ⟨γ.map continuous_subtype_val,fun t => (γ t).property⟩
  have hc (z) (hz : z ∈ W) : ∀ᶠ w in 𝓝[W] z, JoinedIn W x w = JoinedIn W x z := by
    filter_upwards [hh z hz] with w hw
    exact propext ⟨fun h => h.trans hw.symm,fun h => h.trans hw⟩
  rw [constant_component hc _ hx _ hy]
  exact JoinedIn.refl hx


end SharpPeriods.Continuation
