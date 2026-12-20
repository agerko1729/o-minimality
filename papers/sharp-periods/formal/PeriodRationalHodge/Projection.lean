module

public import PeriodRationalHodge.Rank

@[expose] public section

/-!
# Integral points in the kernel and image of a complex-linear map
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}
variable (f : V →ₗ[ℂ] W) (g : (Fin n → ℤ) →ₗ[ℤ] V)

abbrev transfer := f.toAddMonoidHom.toIntLinearMap.comp g

def source : (transfer f g).ker →ₗ[ℤ] f.ker where
  toFun x := ⟨g x.val,x.prop⟩
  map_add' x y := Subtype.ext (g.map_add x.val y.val)
  map_smul' a x := Subtype.ext (g.map_smul a x.val)

abbrev target := (transfer f g).range.subtype

theorem source_range : range (source f g) = Subtype.val ⁻¹' range g := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x.val,rfl⟩
  · rintro ⟨x,h⟩
    have e : f (g x) = 0 := by rw [h]; exact z.prop
    exact ⟨⟨x,e⟩,Subtype.ext h⟩

theorem target_range : range (target f g) = f '' range g := by
  ext z
  constructor
  · rintro ⟨⟨_,x,rfl⟩,rfl⟩; exact ⟨_,⟨x,rfl⟩,rfl⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩; exact ⟨⟨_,x,rfl⟩,rfl⟩

theorem dimension [FiniteDimensional ℂ V] (h : Surjective f) :
    finrank ℂ W + finrank ℂ f.ker = finrank ℂ V := by
  have e := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at e
  exact e

theorem bound_source (h : Submodule.span ℂ (range (source f g)) = ⊤) :
    finrank ℂ f.ker ≤ finrank ℤ (transfer f g).ker ∧
    (finrank ℂ f.ker = finrank ℤ (transfer f g).ker → Full (range (source f g))) := by
  have := Module.free_of_finite_type_torsion_free' (R := ℤ) (M := (transfer f g).ker)
  exact rank _ h

theorem bound_target (h : Submodule.span ℂ (range (target f g)) = ⊤) :
    finrank ℂ W ≤ finrank ℤ (transfer f g).range ∧
    (finrank ℂ W = finrank ℤ (transfer f g).range → Full (range (target f g))) := by
  have : IsTorsionFree ℤ W := .of_smul_eq_zero (fun a x h => by
    have he : (a : ℂ) • x = 0 := by rw [Int.cast_smul_eq_zsmul]; exact h
    simpa using smul_eq_zero.mp he)
  have := Module.Finite.range (transfer f g)
  have := Module.free_of_finite_type_torsion_free' (R := ℤ) (M := (transfer f g).range)
  exact rank _ h

end SharpPeriods.RationalHodge
