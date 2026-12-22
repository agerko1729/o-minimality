module

public import Dulac.TimeChange.Clock
public import Dulac.Dynamics.Transitions

@[expose] public section

/-! # Positive changes of time along finite orbit segments -/

noncomputable section
open Set Function Filter Topology Dulac.Surface

namespace Speissegger.Recovery

set_option autoImplicit false

theorem increasing_inverse {F : ℝ → ℝ} (h : StrictMono F) (hc : Continuous F)
    {x k : ℝ} (hd : HasDerivAt F k x) (hk : k ≠ 0) :
    HasDerivAt (invFun F) k⁻¹ (F x) := by
  have he : ∀ᶠ y in 𝓝 (F x), F (invFun F y) = y := by
    have h₁ : F (x-1) < F x := h (by linarith)
    have h₂ : F x < F (x+1) := h (by linarith)
    filter_upwards [Ioo_mem_nhds h₁ h₂] with y hy
    obtain ⟨z,_,hz⟩ :=
      intermediate_value_Icc (show x-1 ≤ x+1 by linarith) hc.continuousOn (Ioo_subset_Icc_self hy)
    exact invFun_eq ⟨z,hz⟩
  have heq : invFun F (F x) = x := leftInverse_invFun h.injective x
  have hcont : ContinuousAt (invFun F) (F x) := by
    intro U hU
    rw [heq] at hU
    obtain ⟨l,u,⟨hl,hu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
    change ∀ᶠ y in 𝓝 (F x), invFun F y ∈ U
    filter_upwards [Ioo_mem_nhds (h hl) (h hu),he] with y hy hey
    exact hsub ⟨h.lt_iff_lt.mp (hy.1.trans_eq hey.symm),h.lt_iff_lt.mp (hey.trans_lt hy.2)⟩
  exact HasDerivAt.of_local_left_inverse hcont (by rwa [heq]) hk he

theorem finite_clock {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hc : ContinuousOn f (Icc 0 T)) (hp : ∀ t ∈ Icc 0 T, 0 < f t) :
    ∃ (r : ℝ → ℝ) (S : ℝ), 0 < S ∧ r 0 = 0 ∧ r S = T ∧
      ∀ u ∈ Icc 0 S, r u ∈ Icc 0 T ∧ HasDerivAt r (f (r u)) u := by
  let clip := fun t : ℝ => max 0 (min t T)
  have hclip : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have hsub (t) : clip t ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT.le (min_le_right _ _)⟩
  let g := fun t => (f (clip t))⁻¹
  have hg : Continuous g := (hc.comp_continuous hclip hsub).inv₀ (fun t => (hp _ (hsub t)).ne')
  have hpos (t) : 0 < g t := inv_pos.mpr (hp _ (hsub t))
  let F := fun t : ℝ => ∫ u in 0..t, g u
  have hd (t) : HasDerivAt F (g t) t := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have ht : StrictMono F := strictMono_of_hasDerivAt_pos hd hpos
  have hct : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hz : F 0 = 0 := by simp [F]
  have hi : LeftInverse (invFun F) F := leftInverse_invFun ht.injective
  refine ⟨invFun F,F T,hz ▸ ht hT,?_,hi T,fun u hu => ?_⟩
  · simpa only [hz] using hi 0
  rw [← hz] at hu
  obtain ⟨t,hmem,rfl⟩ := intermediate_value_Icc hT.le hct.continuousOn hu
  rw [hi]
  refine ⟨hmem,?_⟩
  have hdi := increasing_inverse ht hct (hd t) (hpos t).ne'
  simpa only [g,clip,min_eq_left hmem.2,max_eq_right hmem.1,inv_inv] using hdi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : E → E} {D : Set E} {x y : E} {c : E → ℝ}

theorem runs_speed (hc : ContinuousOn c D) (hp : ∀ z ∈ D, 0 < c z)
    (he : ∀ z ∈ D, Y z = c z • X z) (h : Runs X D x y) : Runs Y D x y := by
  obtain ⟨T,γ,hT,hx,hy,hγ⟩ := h
  have ht : ContinuousOn γ (Icc 0 T) := fun _ hs => (hγ _ hs).1.continuousAt.continuousWithinAt
  have hs : MapsTo γ (Icc 0 T) D := fun _ hs => (hγ _ hs).2
  obtain ⟨r,S,hS,h₀,h₁,hr⟩ := finite_clock hT (hc.comp ht hs) (fun _ h => hp _ (hs h))
  refine ⟨S,γ ∘ r,hS,?_,?_,fun u hu => ?_⟩
  · simpa only [comp_apply,h₀] using hx
  · simpa only [comp_apply,h₁] using hy
  obtain ⟨hmem,hd⟩ := hr u hu
  obtain ⟨hg,hm⟩ := hγ _ hmem
  exact ⟨(hg.scomp u hd).congr_deriv (he _ hm).symm,hm⟩

theorem runs_speed_iff (hc : ContinuousOn c D) (hp : ∀ z ∈ D, 0 < c z)
    (he : ∀ z ∈ D, Y z = c z • X z) : Runs X D x y ↔ Runs Y D x y := by
  refine ⟨runs_speed hc hp he,runs_speed (hc.inv₀ (fun z hz => (hp z hz).ne'))
    (fun z hz => inv_pos.mpr (hp z hz)) ?_⟩
  intro z hz
  change X z = (c z)⁻¹ • Y z
  rw [he z hz,inv_smul_smul₀ (hp z hz).ne']

end Speissegger.Recovery
