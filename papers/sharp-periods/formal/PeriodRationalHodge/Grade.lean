module

public import PeriodRationalHodge.Kernel

@[expose] public section

/-!
# Lattices induced on adjacent rational weight quotients
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}
variable (U T : Submodule ℂ V) (e : U ≤ T)

abbrev low := U.comap T.subtype
abbrev grade := T ⧸ low U T
abbrev graded (L : Set V) := (low U T).mkQ '' within L T

def includeLow : U →ₗ[ℂ] low U T where
  toFun v := ⟨⟨v.val,e v.prop⟩,v.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ontoLow : Surjective (includeLow U T e) := fun v => ⟨⟨v.val.val,v.prop⟩,rfl⟩

include e in
theorem low_rational (u : Rational L U) : Rational (within L T) (low U T) := by
  let f := includeLow U T e
  have a : f '' within L U = within (within L T) (low U T) := by
    ext v
    constructor
    · rintro ⟨w,h,rfl⟩;exact h
    · intro h;exact ⟨⟨v.val.val,v.prop⟩,h,rfl⟩
  change Submodule.span ℂ (within L U) = ⊤ at u
  unfold Rational
  rw [← a,← Submodule.map_span,u,Submodule.map_top,LinearMap.range_eq_top.mpr (ontoLow U T e)]

include e in
theorem full_grade (h : Full L) (u : Rational L U) (t : Rational L T) : Full (graded U T L) :=
  (quotient (quotient h T t).1 (low U T) (low_rational U T e u)).2

end SharpPeriods.RationalHodge
