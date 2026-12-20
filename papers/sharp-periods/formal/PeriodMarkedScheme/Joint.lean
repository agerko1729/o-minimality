module

public import PeriodMarkedScheme.Boundary
public import PeriodBettiModel.Product

@[expose] public section

/-!
# Joint identification of the fibers of the scheme pair and the moving line
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


variable (x : Pt B)

def insert (z : (model M).bundle.space x) : Input M := ⟨(x,z.val),z.property⟩

def homeo : (actual M).bundle.space x ≃ₜ (model M).bundle.space x where
  toFun z := ⟨coord P z.val,fun i => by
    change coord P z.val≠atPt x (P.a i)
    have h := inside P z.val i
    rwa [show base P z.val=x from z.property] at h⟩
  invFun z := ⟨lift M (insert M x z),base_lift M _⟩
  left_inv z := Subtype.ext (unique P ((base_lift M _).trans (show base P z.val=x from z.property).symm)
    (coord_lift M _))
  right_inv z := Subtype.ext (coord_lift M _)
  continuous_toFun := ((continuous P.t).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((lift_continuous M).comp
    ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _

def comparison : BettiModel.Model (actual M) (model M).space where
  fiber := homeo M
  boundary s z := by
    have h := boundary M z.val
    rw [show base P z.val=s from z.property] at h
    exact h
  forward := (continuous P.t).comp (continuous_snd.comp continuous_subtype_val)
  backward := lift_continuous M

theorem products : (actual M).Trivializes := (comparison M).trivializes (model M).trivializes
theorem stable : RelativeBetti.Local.Stable (actual M) := RelativeBetti.Local.of_product (products M)


end SharpPeriods.MarkedScheme
