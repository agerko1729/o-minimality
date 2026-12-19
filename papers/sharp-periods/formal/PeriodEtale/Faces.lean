module

public import PeriodContinuation.Faces

@[expose] public section

/-!
# Approaching and contracting a face along a larger simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter Cycles.Transport.Flags

open scoped Topology Classical
variable {V : Type} [Fintype V] {D : Set (Face V)}

theorem larger_near (x : unionFaces D) : ∀ᶠ y in 𝓝 x, support x.val ⊆ support y.val := by
  have hi (i : V) : ∀ᶠ y in 𝓝 x, x.val i ≠ 0 → y.val i ≠ 0 := by
    by_cases hx : x.val i = 0
    · exact Eventually.of_forall fun _ h => (h hx).elim
    have hc : Continuous (fun y : unionFaces D => y.val i) := (continuous_apply i).comp continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually_ne hx] with y hy _
    exact hy
  filter_upwards [eventually_all.mpr hi] with y hy
  exact fun i hm => (mem_support i).mpr (hy i ((mem_support i).mp hm))

theorem mix_support {x y : unionFaces D} (h : support x.val ⊆ support y.val)
    {t : unitInterval} (h0 : t ≠ 0) : support (mix t x.val y.val) = support y.val := by
  have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun he => h0 (Subtype.ext he.symm))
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

theorem mix_faces {x y : unionFaces D} (h : support x.val ⊆ support y.val) (t : unitInterval) :
    mix t x.val y.val ∈ unionFaces D := by
  by_cases ht : t = 0
  · simpa only [ht,mix_zero] using x.prop
  obtain ⟨F,hF,he⟩ := y.prop.2
  exact ⟨mix_mem t x.prop.1 y.prop.1,F,hF,(mix_support h ht).trans he⟩

theorem approach {x y : unionFaces D} (h : support x.val ⊆ support y.val) :
    x ∈ closure {z : unionFaces D | support z.val = support y.val} := by
  let g : unitInterval → unionFaces D := fun t => ⟨_,mix_faces h t⟩
  have hc : Continuous g :=
    (continuous_mix continuous_id continuous_const continuous_const).subtype_mk _
  let t : ℕ → unitInterval := fun k => ⟨1 / ((k : ℝ)+1),
    by positivity,by rw [div_le_one (by positivity)]; simp⟩
  have ht : Tendsto t atTop (𝓝 0) := tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have he : g 0 = x := Subtype.ext (mix_zero _ _)
  have hv := (hc.tendsto 0).comp ht
  rw [he] at hv
  refine mem_closure_of_tendsto hv (Eventually.of_forall fun k => mix_support h ?_)
  intro hk
  have hh := congrArg Subtype.val hk
  exact ne_of_gt (by positivity : 0 < 1 / ((k : ℝ)+1)) hh

end SharpPeriods.Etale
