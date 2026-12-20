module

public import PeriodRelativeBettiLocalSystem.Trace

@[expose] public section

/-!
# Simultaneous local product coordinates on rational classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter Cycles.Transport
open scoped Classical Topology

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)

def AllPoints (U : Opens S) := ∀ y (hy : y ∈ U) k, Function.Bijective (pull k (F.insert hy))

theorem all_bijections (hB : Local.Stable F) (hS : Contracts S) (x : S) (A : Set S) (hA : A ∈ 𝓝 x) :
    ∃ U : Opens S, x ∈ U ∧ (U : Set S) ⊆ A ∧ AllPoints F U := by
  rcases hB with hB | hB
  · obtain ⟨W,P,hW,hP⟩ := hB x
    obtain ⟨U,ho,hx,h,⟨K⟩⟩ := hS x _ (inter_mem hW hA)
    refine ⟨⟨U,ho⟩,hx,fun _ hu => (h hu).2,fun y hy k => ?_⟩
    have hu := h.trans inter_subset_left
    have ht : IsIso ((singular k).map (F.ins hx)) := by
      have hi := F.insert_iso P hu K hP hx k
      rw [Family.insert,Functor.map_comp] at hi
      exact IsIso.of_isIso_comp_left ((singular k).map (F.iso x).hom) _
    let _ := ht
    have : IsIso ((singular k).map (F.read P hu)) := IsIso.of_isIso_fac_left
      (((singular k).map_comp _ _).symm.trans ((singular k).congr_map (F.ins_read P hu hx)))
    have : IsIso ((singular k).map (F.ins hy)) := IsIso.of_isIso_fac_right
      (((singular k).map_comp _ _).symm.trans ((singular k).congr_map (F.ins_read P hu hy)))
    have : IsIso ((singular k).map (F.insert hy)) := by
      rw [Family.insert,Functor.map_comp]
      infer_instance
    exact (asIso ((singular k).map (F.insert hy))).toLinearEquiv.dualMap.bijective
  obtain ⟨U,hx,h,hi⟩ := hB.tubes x A hA
  exact ⟨U,hx,h,fun y hy k => Local.bijective_pull k _ (hi y hy k)⟩

variable (k : ℕ) {U : Opens S} (h : AllPoints F U)

def coordinate (x : S) (hx : x ∈ U) : cohom ℚ (F.tube U) k ≃ₗ[ℚ] values F k x :=
  LinearEquiv.ofBijective _ (value_bijective k F U hx (h x hx k))

theorem coordinate_apply (x : S) (hx : x ∈ U) (v : cohom ℚ (F.tube U) k) :
    coordinate F k h x hx v = value F k hx (onOpen k F U v) := rfl

end SharpPeriods.RelativeBetti.LocalSystem
