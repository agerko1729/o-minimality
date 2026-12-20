module

public import PeriodRationalHodge.Projection

@[expose] public section

/-!
# A rational kernel and its quotient inherit full lattices
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}

abbrev within (L : Set V) (U : Submodule ℂ V) : Set U := Subtype.val ⁻¹' L
def Rational (L : Set V) (U : Submodule ℂ V) : Prop := Submodule.span ℂ (within L U) = ⊤

theorem exact_lattice (h : Full L) (f : V →ₗ[ℂ] W) (e : Surjective f) (u : Rational L f.ker) :
    Full (within L f.ker) ∧ Full (f '' L) := by
  have := finite h
  obtain ⟨m,B,hB⟩ := h
  let g := sample B.toLinearMap
  have he : L = range g := hB
  have hs : Submodule.span ℂ (f '' L) = ⊤ := by
    rw [← Submodule.map_span,spans ⟨m,B,hB⟩,Submodule.map_top,LinearMap.range_eq_top.mpr e]
  rw [he,← target_range] at hs
  change Submodule.span ℂ (Subtype.val ⁻¹' L : Set f.ker) = ⊤ at u
  rw [he,← source_range] at u
  obtain ⟨a,ha⟩ := bound_source f g u
  obtain ⟨b,hb⟩ := bound_target f g hs
  have c := (transfer f g).finrank_range_add_finrank_ker
  have d := dimension f e
  have hv : finrank ℂ V = m := B.finrank_eq.symm.trans (by simp)
  have hz : finrank ℤ (Fin m → ℤ) = m := by simp
  rw [he,within,← source_range,← target_range]
  exact ⟨ha (by omega),hb (by omega)⟩

theorem quotient (h : Full L) (U : Submodule ℂ V) (u : Rational L U) :
    Full (within L U) ∧ Full (U.mkQ '' L) := by
  have r : Rational L U.mkQ.ker := by rw [U.ker_mkQ]; exact u
  have q := exact_lattice h U.mkQ U.mkQ_surjective r
  rw [U.ker_mkQ] at q
  exact q

end SharpPeriods.RationalHodge
