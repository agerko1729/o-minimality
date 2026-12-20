module

public import PeriodAlgebraicBundleDiagram

@[expose] public section

/-!
# Representatives of an integration class on ordinary singular cochains
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open Diagram.System Cycles.Chains
open scoped AffineRings

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (E : S.Presentation) (k : ℕ)

abbrev restricted := (S.tame E).total S.square

def pad (v : (restricted S E).E) : S.singular.E :=
  fun i n σ => ((S.tame E).sets i).value (v i) n σ.val

theorem res_pad (v : (restricted S E).E) :
    (S.restrict E).total.f (pad S E v) = v := by
  funext i n σ
  exact dite_eq_left σ.prop

theorem represents (v : S.absolute.Z) :
    ∃ w : S.singular.Z, S.singular.cls w = S.comparison E (S.absolute.cls v) ∧
      (S.restrict E).total.f w.val = (S.integrate E).total.f v.val := by
  obtain ⟨w,hw⟩ := S.singular.onto (S.comparison E (S.absolute.cls v))
  let A := (S.restrict E).total
  let B := (S.integrate E).total
  let U : (restricted S E).Z := ⟨B.f v.val,B.cycle v.val v.prop⟩
  let V : (restricted S E).Z := ⟨A.f w.val,A.cycle w.val w.prop⟩
  have h : (restricted S E).cls (U - V) = 0 := by
    rw [map_sub,sub_eq_zero]
    change B.h (S.absolute.cls v) = A.h (S.singular.cls w)
    rw [hw]
    exact (S.determines E _).symm
  obtain ⟨q,hq⟩ := ((restricted S E).exact _).mp h
  let y := pad S E q
  let z : S.singular.Z := ⟨S.singular.d y,S.singular.square y⟩
  refine ⟨w+z,?_,?_⟩
  · rw [map_add,(S.singular.exact z).mpr ⟨y,rfl⟩,add_zero,hw]
  change A.f (w.val + S.singular.d y) = B.f v.val
  have he : A.f y = q := res_pad S E q
  rw [map_add,← A.chain,he,hq]
  exact add_sub_cancel _ _

end SharpPeriods.GeometricEvaluation
