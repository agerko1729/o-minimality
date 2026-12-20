module

public import PeriodAffineArithmetic.Restriction
public import PeriodArithmeticComparison.Theorem

@[expose] public section

/-!
# Comparison of arithmetic systems on a dense open cover
-/

namespace SharpPeriods.AffineArithmetic

open Set Function Filter AlgebraicBundle

set_option autoImplicit false

noncomputable section

open AlgebraicBundle AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
variable {X : Schemes.Space} {M N : X.left.Modules}
open FreeConnection (space model fieldFrame coefficient standard sheaf)
variable (C : Chart M) (F : Connection M)
variable [AlgebraicGeometry.Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

def Realized : Prop :=
  ∃ (N : (space C.ring).left.Modules) (_ : SheafOfModules.IsLocallyFree N) (_ : SheafOfModules.IsFiniteType N)
    (G : Connection N), WeylKatz.Bundle.Global G ∧ Nonempty (RationalTransport.Iso G (restriction C F))

theorem local_model (h : Realized C F) (hs : RegularSingular F) :
    Nonempty (IntegralModels.Model (IntegralModels.row C.d (C.matrix F))) := by
  obtain ⟨_,_,_,_,ha,⟨e⟩⟩ := h
  exact integral C F (ArithmeticOpen.comparison e ha ((chart_regular C F).mpr ((AlgebraicBundle.singular_iff F).mp hs C)))

def Near (x : X.left) := ∃ C : Chart M, x ∈ C.U.val ∧ Realized C F

theorem dense (U : X.left.Opens) (hd : Dense (U : Set X.left)) (hs : RegularSingular F)
    (h : ∀ x ∈ U, Near F x) : WeylKatz.Bundle.Global F := by
  apply ArithmeticOpen.dense F U hd
  intro x hx
  obtain ⟨B,hb,ha⟩ := h x hx
  exact ⟨B,hb,local_model B F ha hs⟩

def Claims : Prop :=
  ∀ (X : Schemes.Space) [Smooth X.hom] (M : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M),
    (∀ C : Chart M, WeylKatz.Bundle.Global (restriction C F) ↔
      Nonempty (IntegralModels.Model (IntegralModels.row C.d (C.matrix F)))) ∧
    (∀ U : X.left.Opens, Dense (U : Set X.left) → RegularSingular F → (∀ x ∈ U, Near F x) →
      WeylKatz.Bundle.Global F ∧ Rational F ∧ DefinableFrames F)

theorem verified : Claims := by
  intro _ _ _ _ _ F
  refine ⟨fun C => ⟨integral C F,chart_global C F⟩,fun U hd hs h => ?_⟩
  have ha := dense F U hd hs h
  exact ⟨ha,IntegralTraits.rational F ha,ha.frames F⟩

end
end SharpPeriods.AffineArithmetic
