module

public import PeriodTensorConnection.Compare
public import PeriodArithmeticOpen
public import PeriodFreeConnection.Fraction

@[expose] public section

/-!
# Global nilpotence of the algebraic extension from a principal open
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

open FreeConnection

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} {F : FormalConnection.Flat B (Fin r → B)} {q : A}
  (E : ApparentLattice.Extension F q) [IsLocalization.Away q B]

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {n k : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin k))
  (S : Split A E.lattice) [Smooth (space A).hom] [SheafOfModules.IsLocallyFree S.sh]

variable [Smooth (space B).hom]

theorem transfer_open {L : Type} [Field L] [Algebra ℂ L] (p : FieldPoint (space A) L)
    (t : FieldPoint (space B) L)
    (eq : ∀ b, Schemes.algebraMapOf t (algebraMap A B b) = Schemes.algebraMapOf p b)
    {d : ℕ} (Z : Lattice.Calculus L (Fin d)) (hz : FieldPoint.ComplexLinear Z)
    (hc : Spread.Commuting Z) (hg : Mixed.Global (t.partials (model D F) Z hz hc)) :
    Mixed.Global (p.partials (S.model C E.connection) Z hz hc) := by
  obtain ⟨v,_,hv⟩ := compare E C D S p _ eq
  apply transfer Z (v.trans (coordinates t r).symm) _ hg
  intro i w
  apply (coordinates t r).injective
  rw [LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    FreeConnection.equivalent D F t Z hz hc i,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  exact hv _ w

variable [IsDomain A]

theorem arithmetic (hq : q ≠ 0) (hf : WeylKatz.Bundle.Global (model D F)) :
    WeylKatz.Bundle.Global (S.model C E.connection) := by
  intro J s
  let p := J.origin s
  let T := J.generic s
  let a := Schemes.algebraMapOf p
  have ha : IsUnit (a q) := isUnit_iff_ne_zero.mpr (by
    rw [← map_zero a]
    exact (fraction p (J.function_field s)).1.ne hq)
  let g := IsLocalization.Away.liftAlgHom (S := B) q ha
  let t := Schemes.specMap g
  have he : Schemes.algebraMapOf t = g := Schemes.spec_inj (Schemes.spec_recover t)
  have eq (b : A) : Schemes.algebraMapOf t (algebraMap A B b) = Schemes.algebraMapOf p b := by
    rw [he]
    exact IsLocalization.Away.lift_eq q (g := a.toRingHom) ha b
  exact transfer_open E C D S p t eq T.D _ _
    (ArithmeticOpen.Here.field _ t T.frame T.D T.extension_rule _ _
      (ArithmeticOpen.everywhere _ hf _))

end SharpPeriods.TensorConnection
