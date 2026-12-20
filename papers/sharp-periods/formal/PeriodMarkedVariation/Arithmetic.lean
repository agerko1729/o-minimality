module

public import PeriodMarkedVariation.Integration

@[expose] public section

/-!
# Rational splitting and algebraic presentation of the mixed pair
-/

noncomputable section

namespace SharpPeriods.MarkedVariation

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]


theorem finite_base : Algebra.FiniteType ℂ B :=
  RingHom.finiteType_algebraMap.mp ((HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)
    (φ:=CommRingCat.ofHom (algebraMap ℂ B))).mp (inferInstanceAs (LocallyOfFiniteType (affine B).hom)))

def presentation : (DeligneLine.D M).Presentation := fun i => by
  have := DeligneLine.verified.smooth M i
  have : Algebra.FiniteType ℂ ((DeligneLine.D M).R i) := Algebra.FiniteType.trans (finite_base (B:=B)) inferInstance
  exact AffineRings.affine _

theorem rational_map {A C : Type} [AddCommGroup A] [AddCommGroup C] [Module ℂ A] [Module ℂ C]
    (u : A ≃ₗ[ℂ] C) {L : Set A} {L' : Set C} (h : RationalHodge.Agrees u L L') (V : Submodule ℂ A) :
    RationalHodge.Rational L' (V.map u.toLinearMap) ↔ RationalHodge.Rational L V := by
  let e : V ≃ₗ[ℂ] V.map u.toLinearMap := u.ofSubmodules _ _ rfl
  have s : e '' RationalHodge.within L V=RationalHodge.within L' (V.map u.toLinearMap) := by
    ext y
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image]
    exact (h v.val).symm
  unfold RationalHodge.Rational
  have k : (Submodule.span ℂ (RationalHodge.within L V)).map e.toLinearMap=
      Submodule.span ℂ (RationalHodge.within L' (V.map u.toLinearMap)) :=
    (Submodule.map_span _ _).trans (congrArg (Submodule.span ℂ) s)
  rw [← k,← LinearMap.range_eq_top.mpr e.surjective,← Submodule.map_top]
  exact (Submodule.map_injective_of_injective (f:=e.toLinearMap) e.injective).eq_iff

theorem splits (x : Pt B) :
    RationalHodge.Rational ((pair M).lattice.carrier x) (upper M x) ↔
      ∀ j i,DeligneLineExtension.Torsion (atPt x (M.ratio i j:B)) := by
  rw [upper,rational_map (read M x) (integral M x)]
  refine (DeligneLineExtension.criterion ((model M).distinct x)).trans ?_
  simp only [← ratio]
  rfl


end SharpPeriods.MarkedVariation
