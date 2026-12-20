module

public import PeriodHodgeSystem.Quotients

@[expose] public section

/-!
# Independence of a basis lifted from a weight quotient
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {d k : ℕ} {low high : Submodule ℂ V}
  {s : Vec d →ₗ[ℂ] V} {t : Vec k →ₗ[ℂ] V}

namespace Adapted

private abbrev lower (W U : Submodule ℂ V) := W.comap U.subtype

private theorem mk_iff (u v : high) :
    (lower low high).mkQ u = (lower low high).mkQ v ↔ u.val - v.val ∈ low := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  rfl

private def chart (h : Adapted low high s) : Vec d ≃ₗ[ℂ] high ⧸ lower low high := by
  let f := (lower low high).mkQ.comp (s.codRestrict high h.mem)
  apply LinearEquiv.ofBijective f
  constructor
  · intro u v he
    apply sub_eq_zero.mp
    apply h.independent
    rw [map_sub]
    exact (mk_iff _ _).mp he
  · intro v
    obtain ⟨w, rfl⟩ := (lower low high).mkQ_surjective v
    obtain ⟨a, ha⟩ := h.spans w w.property
    exact ⟨a, ((mk_iff _ _).mpr ha).symm⟩

theorem dim (h : Adapted low high s) (g : Adapted low high t) : d = k := by
  simpa [Vec] using (h.chart.trans g.chart.symm).finrank_eq

/-- The transition is constant when the two sets of lifts are
horizontal and the lower weight is flat. -/
theorem transition (h : Adapted low high s) {b : Vec d →ₗ[ℂ] V} (g : Adapted low high b) :
    ∃ T : Mat d, IsUnit T ∧ ∀ a, b a - s (T *ᵥ a) ∈ low := by
  let e := g.chart.trans h.chart.symm
  let T := LinearMap.toMatrix' e.toLinearMap
  have he (v) : T *ᵥ v = e v := LinearMap.toMatrix'_mulVec _ _
  refine ⟨T, mulVec_injective_iff_isUnit.mp (by
    intro x y hk
    exact e.injective (by simpa only [he] using hk)), fun a => ?_⟩
  rw [he]
  have k : g.chart a = h.chart (e a) := (h.chart.apply_symm_apply _).symm
  exact (mk_iff ⟨b a, g.mem a⟩ ⟨s (e a), h.mem _⟩).mp k

end Adapted

end SharpPeriods.Hodge
