module

public import PeriodFreeConnection.Fraction
public import PeriodFreeConnection.Partial
public import PeriodWeylKatz.Bundle

@[expose] public section

/-!
# Testing global nilpotence of an affine module on fraction fields
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))

open SharpPeriods.Lattice Horizontal.Principal Descent

/-- The field test uses the original coordinate module, so it does
not quantify over local frames of the sheaf. -/
def Arithmetic : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L] [Algebra A L] [IsScalarTower ℂ A L] [IsFractionRing A L],
    ∀ (m : ℕ) [Algebra (FunctionField m) L] [Module.Finite (FunctionField m) L],
    (∀ z, algebraMap ℂ L z = algebraMap (FunctionField m) L (coefficients z)) →
    ∀ (T : Calculus L (Fin m)), Extends T ordinary →
    ∀ (hz : FieldPoint.ComplexLinear T) (hc : Spread.Commuting T),
      Mixed.Global (partials D F (IsScalarTower.toAlgHom ℂ A L) T hz hc)

variable [IsDomain A] [Smooth (space A).hom] {D F} (h : Arithmetic D F)

include h in
theorem Arithmetic.generic {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)
    (hp : p.Generic) (m : ℕ) [Algebra (FunctionField m) L] [Module.Finite (FunctionField m) L]
    (he : ∀ z, algebraMap ℂ L z = algebraMap (FunctionField m) L (coefficients z))
    (T : Calculus L (Fin m)) (hT : Extends T ordinary)
    (hz : FieldPoint.ComplexLinear T) (hc : Spread.Commuting T) :
    Mixed.Global (p.partials (model D F) T hz hc) := by
  let g := Schemes.algebraMapOf p
  let _ : Algebra A L := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ A L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  obtain ⟨hi,hs⟩ := fraction p hp
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : IsFractionRing A L := IsFractionRing.of_field A L fun z => by
    obtain ⟨a,b,hab,hb⟩ := hs z
    exact ⟨a,b,(eq_div_iff hb).mpr ((mul_comm _ _).trans hab.symm)⟩
  exact transfer T (coordinates p r) (equivalent D F p T hz hc) (h L m he T hT hz hc)

include h in
theorem Arithmetic.global : WeylKatz.Bundle.Global (model D F) := by
  intro C s
  let T := C.generic s
  exact h.generic (C.origin s) (C.function_field s) C.n T.coordinates.constants T.D T.extension_rule _ _

end SharpPeriods.FreeConnection
