module

public import PeriodRationalHodge.Integer

@[expose] public section

/-!
# The complex dimension criterion for a full integer lattice
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}

theorem spans (h : Full L) : Submodule.span ℂ L = ⊤ := by
  obtain ⟨m,B,rfl⟩ := h
  exact (span_sample B.toLinearMap).trans (LinearMap.range_eq_top.mpr B.surjective)

theorem finite (h : Full L) : FiniteDimensional ℂ V := by
  obtain ⟨m,B,_⟩ := h
  exact FiniteDimensional.of_surjective B.toLinearMap B.surjective

variable {A : Type} [AddCommGroup A] [Module.Finite ℤ A] [Module.Free ℤ A] (g : A →ₗ[ℤ] V)

theorem rank (h : Submodule.span ℂ (range g) = ⊤) :
    finrank ℂ V ≤ finrank ℤ A ∧ (finrank ℂ V = finrank ℤ A → Full (range g)) := by
  let e := (Module.finBasis ℤ A).equivFun.symm
  let u := g.comp e.toLinearMap
  let p := extend u
  have he : range (sample p) = range g := by
    rw [show sample p = u from extends_eq u]
    exact e.surjective.range_comp g
  have hp : Surjective p := LinearMap.range_eq_top.mp (by rw [← span_sample,he,h])
  have := FiniteDimensional.of_surjective p hp
  have eq : finrank ℂ (Vec (finrank ℤ A)) = finrank ℤ A := by simp
  refine ⟨eq ▸ LinearMap.finrank_le_finrank_of_surjective hp,fun a => ?_⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (eq.trans a.symm)).mpr hp
  exact ⟨_,LinearEquiv.ofBijective p ⟨hi,hp⟩,he.symm⟩

end SharpPeriods.RationalHodge
