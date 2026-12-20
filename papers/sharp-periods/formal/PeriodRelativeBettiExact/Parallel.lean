module

public import PeriodRelativeBettiExact.Path
public import PeriodRelativeBettiExact.System
public import PeriodRelativeBettiMonodromy.Rational

@[expose] public section

/-!
# All arrows of the realized sequence commute with the actual Betti path transport
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes HodgeComparison HodgeBundles
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

namespace Triple

variable {S : Space} [Smooth S.hom] (A : Triple S) (h : A.Stable) (j : Degree)
  {s t : Point S} (γ : Path s t)

abbrev moveQ : (A.fiber s).term ℚ j ≃ₗ[ℚ] (A.fiber t).term ℚ j :=
  Monodromy.cohomMove (A.object h j) γ

abbrev moveC : (A.fiber s).vector j ≃ₗ[ℂ] (A.fiber t).vector j :=
  Monodromy.forms (A.object h j) γ

theorem moves (a : (A.fiber s).term ℚ j) (b : (A.fiber t).term ℚ j) :
    A.moveQ h j γ a = b ↔ A.Travels γ ℚ j a b :=
  Monodromy.cohom_iff (A.object h j) γ a b

theorem rational_path (z : (A.fiber s).term ℚ j) :
    A.moveQ h j.next γ ((A.fiber s).arrow ℚ j z) = (A.fiber t).arrow ℚ j (A.moveQ h j γ z) :=
  (A.moves h j.next γ _ _).mpr (A.travels γ ℚ j ((A.moves h j γ _ _).mp rfl))

theorem translated (z : (A.fiber s).term ℚ j) :
    A.moveC h j γ ((A.fiber s).evaluate rational j z) = (A.fiber t).evaluate rational j (A.moveQ h j γ z) :=
  (Monodromy.travelsQ _ _ (h j.tag) γ 1 γ.target z _).mpr ((A.moves h j γ z _).mp rfl)

theorem complex_path (v : (A.fiber s).vector j) :
    A.moveC h j.next γ ((A.fiber s).linear j v) = (A.fiber t).linear j (A.moveC h j γ v) := by
  let f := (A.moveC h j.next γ).toLinearMap.comp ((A.fiber s).linear j)
  let g := ((A.fiber t).linear j).comp (A.moveC h j γ).toLinearMap
  have eq : f = g := by
    apply RationalHodge.determines ((A.object h j).lattice.full s)
    intro u hu
    obtain ⟨a,ha⟩ := Scalar.contains _ _ hu
    let z := (Scalar.identify ℚ ((A.fiber s).space j.tag) j.k).symm a
    have hz : (A.fiber s).evaluate rational j z = u :=
      (congrArg (Scalar.embedding _ _) ((Scalar.identify ℚ _ _).apply_symm_apply a)).trans ha
    change A.moveC h j.next γ ((A.fiber s).linear j u) = (A.fiber t).linear j (A.moveC h j γ u)
    rw [← hz,Row.comparison,A.translated,A.translated,Row.comparison,A.rational_path]
  exact LinearMap.congr_fun eq v

namespace System
variable {A h} {d : ℤ} (D : A.System h d)

def carry : Fibre (D j).M s ≃ₗ[ℂ] Fibre (D j).M t :=
  (((D j).image.identify.toDR s).symm.trans (A.moveC h j γ)).trans ((D j).image.identify.toDR t)

theorem carry_apply (z : (A.fiber s).vector j) :
    D.carry j γ ((D j).image.identify.toDR s z) = (D j).image.identify.toDR t (A.moveC h j γ z) :=
  congrArg (fun w => (D j).image.identify.toDR t (A.moveC h j γ w)) (((D j).image.identify.toDR s).symm_apply_apply z)

theorem horizontal (v : Fibre (D j).M s) :
    D.carry j.next γ (Map.fiber (D.map j) s v) = Map.fiber (D.map j) t (D.carry j γ v) := by
  obtain ⟨z,rfl⟩ := ((D j).image.identify.toDR s).surjective v
  apply (congrArg (D.carry j.next γ) (D.square j s z)).trans
  apply (D.carry_apply j.next γ _).trans
  apply (congrArg ((D j.next).image.identify.toDR t) (A.complex_path h j γ z)).trans
  exact (D.square j t _).symm.trans (congrArg (Map.fiber (D.map j) t) (D.carry_apply j γ z).symm)

end System
end Triple

end SharpPeriods.RelativeBetti.LongExact
