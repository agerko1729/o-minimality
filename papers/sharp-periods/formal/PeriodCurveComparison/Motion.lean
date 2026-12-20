module

public import PeriodCurveComparison.Pole
public import PeriodCurveComparison.Growth

@[expose] public section

/-!
# Moving a pole through a connected component of the complement
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Runge
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {s : Finset ℂ}
variable (X : C(T,ℂ))

theorem motion {V : Set ℂ} (hv : IsPreconnected V) (h : ∀ z ∈ V, ∀ i, z ≠ X i)
    (hne : (V ∩ good X s).Nonempty) : V ⊆ good X s := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hv
  let g : V → C(T,ℂ) := fun z => kernel X z (h z z.property)
  have hc : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_subtype_val.comp continuous_fst).sub (X.continuous.comp continuous_snd)).inv₀
      (fun z => sub_ne_zero.mpr (h _ z.1.property z.2))
  let R : Set V := Subtype.val ⁻¹' good X s
  have he : R = g ⁻¹' (algebra X s : Set C(T,ℂ)) :=
    Set.ext fun z => kernel_iff X z.val (h z z.property)
  have hd : IsClosed R := he.symm ▸ (restrictions X s).isClosed_topologicalClosure.preimage hc
  have ho : IsOpen R := (good_open X).preimage continuous_subtype_val
  obtain ⟨a,ha,hb⟩ := hne
  have hr : R = univ := IsClopen.eq_univ ⟨hd,ho⟩ ⟨⟨a,ha⟩,hb⟩
  intro z hz
  exact show (⟨z,hz⟩ : V) ∈ R from hr.symm ▸ mem_univ _

theorem exterior (s : Finset ℂ) : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → z ∈ good X s := by
  have ht : Tendsto (fun z : ℂ => 1 - z⁻¹ • coord X s) (cocompact ℂ) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : algebra X s))).sub
      ((inv_limit.mono_right nhdsWithin_le_nhds).smul_const (coord X s))
  have he : ∀ᶠ z in cocompact ℂ, z ∈ good X s := by
    filter_upwards [ht (Units.isOpen.mem_nhds isUnit_one),
      (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz hn
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hz
    apply (good_iff X z).mpr
    refine ⟨(z⁻¹ • a).val,(z⁻¹ • a).property,fun i => ?_⟩
    have e := congrArg (fun u : algebra X s => u.val i) ha
    change (1-z⁻¹*X i)*a.val i = 1 at e
    change (z-X i)*(z⁻¹ * a.val i) = 1
    rw [← mul_assoc,sub_mul,mul_inv_cancel₀ (show z ≠ 0 from hn),mul_comm (X i),e]
  obtain ⟨K,hK,h⟩ := hasBasis_cocompact.mem_iff.mp he
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  exact ⟨R,fun z hz => h (fun e => hz.not_ge (hR z e))⟩

end Runge

end SharpPeriods.CurveComparison
