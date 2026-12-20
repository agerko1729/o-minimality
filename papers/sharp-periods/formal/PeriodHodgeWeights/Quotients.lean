module

public import PeriodRationalHodge

@[expose] public section

/-!
# Integral coordinates on the quotient by a rational subspace
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open Hodge Matrix
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {L : Set V} {W : Submodule ℂ V} {r : ℕ}

structure Coordinates (L : Set V) (W : Submodule ℂ V) {r : ℕ} (a : V →ₗ[ℂ] Vec r) : Prop where
  kernel : a.ker = W
  onto : Surjective a
  integers : a '' L = range intVector

theorem coordinates (hL : Full L) (hW : RationalHodge.Rational L W) :
    ∃ (r : ℕ) (a : V →ₗ[ℂ] Vec r), Coordinates L W a := by
  obtain ⟨r,u,hu⟩ := (RationalHodge.quotient hL W hW).2
  refine ⟨r,u.symm.toLinearMap.comp W.mkQ,?_,u.symm.surjective.comp W.mkQ_surjective,?_⟩
  · ext v
    change u.symm (W.mkQ v) = 0 ↔ v ∈ W
    rw [map_eq_zero_iff u.symm u.symm.injective,← LinearMap.mem_ker,W.ker_mkQ]
  change (u.symm ∘ W.mkQ) '' L = _
  rw [image_comp,hu,← range_comp]
  simp only [comp_def,LinearEquiv.symm_apply_apply]

variable {a b : V →ₗ[ℂ] Vec r}

theorem factor (ha : Coordinates L W a) (hb : Coordinates L W b) :
    ∃ c : Vec r →ₗ[ℂ] Vec r, ∀ v, c (a v) = b v := by
  obtain ⟨t,ht⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ha.onto)
  refine ⟨b.comp t,fun v => ?_⟩
  have h : t (a v) - v ∈ a.ker := by
    change a (t (a v) - v) = 0
    rw [map_sub,show a (t (a v)) = a v from LinearMap.congr_fun ht _,sub_self]
  rw [ha.kernel,← hb.kernel,LinearMap.mem_ker,map_sub] at h
  exact sub_eq_zero.mp h

end SharpPeriods.HodgeWeights
