module

public import PeriodDeligneLineBase.Points
public import PeriodDeligneLineBetti
public import PeriodMarkedMotion

@[expose] public section

/-!
# The affine scheme pair of a moving configuration
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


abbrev Pt (B : Type) [CommRing B] [Algebra ℂ B] := Point (affine B)
abbrev atPt (x : Pt B) := Schemes.algebraMapOf x

theorem continuous (b : B) : Continuous (fun x : Pt B => atPt x b) :=
  (AffineRings.continuous_eval b).comp (affineHomeo B).continuous_invFun

abbrev projection (P : Poles B n) : affine P.Ring ⟶ affine B :=
  specMap (IsScalarTower.toAlgHom ℂ B P.Ring)

abbrev inclusion : affine (Marks.Ring B m) ⟶ affine P.Ring :=
  specMap (M.eval.restrictScalars ℂ)

instance closed : IsClosedImmersion (inclusion M).left :=
  IsClosedImmersion.spec_of_surjective _ M.onto

abbrev fiber (x : Pt B) := DeligneLineBase.marks (atPt x) M

def model : MarkedMotion.Family (Pt B) n m where
  a x i := atPt x (P.a i)
  b x j := atPt x (M.b j)
  poles i := continuous (P.a i)
  marks j := continuous (M.b j)
  distinct x := DeligneLineBetti.distinct (fiber M x)

theorem ratio (i : Fin n) (j : Fin m) (x : Pt B) :
    (model M).ratio i j x=atPt x (M.ratio i j:B) := by
  simp only [Marks.ratio,Units.val_mul,map_mul,map_units_inv,IsUnit.unit_spec,map_sub]
  rfl

abbrev actual : RelativeBetti.Family (Pt B) (Pt P.Ring) :=
  RelativeBetti.family (projection P) (inclusion M)


end SharpPeriods.MarkedScheme
