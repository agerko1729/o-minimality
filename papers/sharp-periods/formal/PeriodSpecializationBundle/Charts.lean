module

public import PeriodAlgebraicBundle.Connection
public import PeriodSpecializationBoundary.Theorem

@[expose] public section

/-!
# A Zariski-local specialization test
-/

namespace SharpPeriods.SpecializationBundle

open AlgebraicGeometry AlgebraicBundle SpecializationModules SpecializationBoundary

set_option autoImplicit false

noncomputable section

/-!
## The actual algebraic connection of a smooth framed chart
-/

section Affine

open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M)

def moduleAt (U : Op X) : Differential (Op.ring U) where
  sections := Op.sections U M
  connection := F.affine U

variable {C : SpecializationModules.Class} (h : Operations C) (hb : Boundary C) (U : Chart M)

include h hb in
theorem chart (hp : C (moduleAt F U.U)) : CurveTest.Test U.t (U.matrix F) :=
  coordinate_test hb h hp U.coordinates U.frame

include hb in
theorem finite_chart (hp : Admitted C (moduleAt F U.U) U.n) : CurveTest.Test U.t (U.matrix F) := by
  let V := (SpecializationEtale.Frame.space ℂ (Fin U.n)).transport (MvPolynomial.aeval U.t)
    (SpecializationModules.etale U.coordinates)
  let S : Forms (Op.ring U.U) U.n U.r := ⟨U.t,U.matrix F⟩
  exact SpecializationBoundary.test (S := S) hb hp V (model U.coordinates (moduleAt F U.U) U.frame)

end Affine

/-!
## A Zariski-local specialization test
-/

section Cover

open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} (F : Connection M) (C : SpecializationModules.Class)

/-- Membership on a covering by smooth framed charts of the scheme. -/
def Locally : Prop :=
  ∀ x : X.left, ∃ U : Chart M, x ∈ U.U.val ∧ C (moduleAt F U.U)

/-- Only a fixed number of smooth nearby operations is used on
each chart. The classes on the various charts can be different. -/
def Covered : Prop :=
  ∀ x : X.left, ∃ U : Chart M, x ∈ U.U.val ∧
    ∃ A : SpecializationModules.Class, Boundary A ∧ Admitted A (moduleAt F U.U) U.n

variable {F C}

theorem Locally.covered (hp : Locally F C) (h : Operations C) (hb : Boundary C) : Covered F := by
  intro x
  obtain ⟨U,hx,hm⟩ := hp x
  exact ⟨U,hx,C,hb,h.admitted hm (model U.coordinates (moduleAt F U.U) U.frame) U.n⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem locally (h : ∀ U : Chart M, C (moduleAt F U.U)) : Locally F C := by
  intro x
  obtain ⟨U,hx,_⟩ := shrink M ⊤ x (by trivial)
  exact ⟨U,hx,h U⟩

end Cover

end
end SharpPeriods.SpecializationBundle
