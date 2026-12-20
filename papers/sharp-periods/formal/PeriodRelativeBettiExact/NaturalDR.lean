module

public import PeriodRelativeBettiExact.Functor
public import PeriodRelativeBettiExact.System
public import PeriodRelativeBettiExact.Natural

@[expose] public section

/-!
# Functoriality of the differential-module sequence for maps of scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComparison HodgeBundles
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

namespace Triple.Hom

variable {S : Schemes.Space} [Smooth S.hom] {A B C : Triple S}
  {ha : A.Stable} {hb : B.Stable} {hc : C.Stable} {d : ℤ}
  (f : A.Hom B) (g : B.Hom C) (D : A.System ha d) (E : B.System hb d) (F : C.System hc d) (j : Degree)

def lift : PerverseMorphisms.arrow (E j) (D j) := (f.operation j).lift (E j) (D j)

theorem compares : PerverseMorphisms.Compares (E j) (D j) (f.lift D E j) (f.operation j).perverse :=
  (f.operation j).compares _ _

theorem natural_lift : (f.lift D E j).val ≫ D.map j = E.map j ≫ (f.lift D E j.next).val := by
  have h := congrArg (fun k : Operation (B.position j) (A.position j.next) => k.lift (E j) (D j.next)) (f.intertwines j)
  exact congrArg Subtype.val (((f.operation j).lift_comp (A.operation j) (E j) (D j) (D j.next)).symm.trans
    (h.trans ((B.operation j).lift_comp (f.operation j.next) (E j) (E j.next) (D j.next))))

theorem id_lift : ((id A).lift D D j).val = 𝟙 _ := by
  unfold lift
  rw [identity]
  exact congrArg Subtype.val (Operation.lift_id (P := A.position j) (D j))

theorem comp_lift : ((f.comp g).lift D F j).val = (g.lift E F j).val ≫ (f.lift D E j).val := by
  unfold lift
  rw [compose]
  exact congrArg Subtype.val ((g.operation j).lift_comp (f.operation j) (F j) (E j) (D j))

variable (x : Schemes.Point S)

abbrev primal := RelativeBetti.pull j.k ((f.fiber x).a j.tag)

theorem square (z : (B.fiber x).vector j) :
    Map.fiber (f.lift D E j).val x ((E j).image.identify.toDR x z) =
      (D j).image.identify.toDR x (f.primal j x z) :=
  (f.operation j).square (E j) (D j) x (f.primal j x)
    (fun a => (rational.natural _ _ a).symm) z

theorem complex (z : (B.fiber x).term ℂ j) :
    Map.fiber (f.lift D E j).val x (E.realization j x z) = D.realization j x ((f.fiber x).arrow ℂ j z) :=
  (f.square D E j x _).trans (congrArg ((D j).image.identify.toDR x) (Scalar.identify_natural ℂ _ _ _ z).symm)

theorem coefficients {K : Type} [CommRing K] (u : Change K) (z : (B.fiber x).term K j) :
    Map.fiber (f.lift D E j).val x ((E j).image.identify.toDR x ((B.fiber x).evaluate u j z)) =
      (D j).image.identify.toDR x ((A.fiber x).evaluate u j ((f.fiber x).arrow K j z)) :=
  (f.square D E j x _).trans (congrArg ((D j).image.identify.toDR x) (u.natural _ _ z).symm)

end Triple.Hom

end SharpPeriods.RelativeBetti.LongExact
