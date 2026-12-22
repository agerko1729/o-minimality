module

public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Extending a trajectory across both finite endpoints

The trajectory can be continued by its endpoint tangent lines. It
then solves the differential equation on the entire closed interval.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Endpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → E} {γ : ℝ → E} {x y : E}


variable {s t : ℝ}

private def line (x w : E) (s r : ℝ) := x + (r-s) • w

private lemma tangent (x w : E) (s : ℝ) : HasDerivAt (line x w s) w s := by
  have h := (((hasDerivAt_id' s).sub_const s).smul_const w).const_add x
  rw [one_smul] at h
  exact h

theorem close (h : s < t) (hd : ∀ r ∈ Ioo s t, HasDerivAt γ (X (γ r)) r)
    (hx : Tendsto γ (𝓝[>] s) (𝓝 x)) (hy : Tendsto γ (𝓝[<] t) (𝓝 y))
    (hX : ContinuousAt X x) (hY : ContinuousAt X y) :
    ∃ η : ℝ → E, η s = x ∧ η t = y ∧ EqOn η γ (Ioo s t) ∧
      ∀ r ∈ Icc s t, HasDerivAt η (X (η r)) r := by
  let η := fun r => if r ≤ s then line x (X x) s r
    else if t ≤ r then line y (X y) t r else γ r
  have hs : η s = x := by simp [η,line]
  have ht : η t = y := by simp [η,line,h.not_ge]
  have he : EqOn η γ (Ioo s t) := fun _ hr => by simp [η,hr.1.not_ge,hr.2.not_ge]
  have hi (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt η (X (η r)) r := by
    rw [he hr]
    exact (hd r hr).congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hr).mono fun _ hz => he hz)
  have hf : DifferentiableOn ℝ η (Ioo s t) :=
    fun r hr => (hi r hr).differentiableAt.differentiableWithinAt
  have hc {l : Filter ℝ} {z : E} (hu : ∀ᶠ r in l, r ∈ Ioo s t) (hz : Tendsto γ l (𝓝 z))
      (hX : ContinuousAt X z) : Tendsto η l (𝓝 z) ∧ Tendsto (deriv η) l (𝓝 (X z)) := by
    have hl := hz.congr' (hu.mono fun _ hr => (he hr).symm)
    exact ⟨hl,(hX.tendsto.comp hl).congr' (hu.mono fun _ hr => (hi _ hr).deriv.symm)⟩
  refine ⟨η,hs,ht,he,?_⟩
  intro r hr
  rcases hr.1.eq_or_lt with rfl | h₀
  · rw [hs]
    obtain ⟨hl,hg⟩ := hc (Ioo_mem_nhdsGT h) hx hX
    have hh : ContinuousWithinAt η (Ioo s t) s := by
      rw [ContinuousWithinAt,hs]
      exact hl.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    have hn := hasDerivWithinAt_Ici_of_tendsto_deriv hf hh (Ioo_mem_nhdsGT h) hg
    have hm : HasDerivWithinAt η (X x) (Iic s) s :=
      (tangent x (X x) s).hasDerivWithinAt.congr_of_mem
        (fun _ hh => ite_eq_left hh) (mem_Iic.mpr le_rfl)
    simpa using hm.union hn
  rcases hr.2.lt_or_eq with h₁ | he'
  · exact hi r ⟨h₀,h₁⟩
  subst r
  rw [ht]
  obtain ⟨hl,hg⟩ := hc (Ioo_mem_nhdsLT h) hy hY
  have hh : ContinuousWithinAt η (Ioo s t) t := by
    rw [ContinuousWithinAt,ht]
    exact hl.mono_left (nhdsWithin_mono _ Ioo_subset_Iio_self)
  have hn := hasDerivWithinAt_Iic_of_tendsto_deriv hf hh (Ioo_mem_nhdsLT h) hg
  have hm : HasDerivWithinAt η (X y) (Ici t) t :=
    (tangent y (X y) t).hasDerivWithinAt.congr_of_mem (fun u hu => by
      change t ≤ u at hu
      simp [η,hu,(h.trans_le hu).not_ge]) (mem_Ici.mpr le_rfl)
  simpa using hn.union hm

end Speissegger.Endpoint
