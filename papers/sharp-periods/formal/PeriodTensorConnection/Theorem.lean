module

public import PeriodTensorConnection.Arithmetic
public import PeriodTensorConnection.Horizontal

@[expose] public section

/-!
# An arithmetic differential lattice extends as an algebraic connection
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
open scoped Topology AlgebraicGeometry Schemes
variable {n k : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin k))
  [Smooth (space A).hom] [Algebra.Smooth ℂ A] [IsDomain A]
variable [Smooth (space B).hom]

include E C in
theorem sheafComparison (hq : q ≠ 0) (hf : WeylKatz.Bundle.Global (model D F)) :
    ∃ (M : (space A).left.Modules) (_ : SheafOfModules.IsLocallyFree M)
      (_ : SheafOfModules.IsFiniteType M) (G : Connection M),
        WeylKatz.Bundle.Global G ∧ Nonempty (ArithmeticPullback.Identifies (model D F) G id (base A B)) := by
  have := E.finite
  have := projective C E.connection
  obtain ⟨S⟩ := exists_split (A := A) (M := E.lattice)
  have := S.locallyFree C E.connection
  exact ⟨S.sh,inferInstance,inferInstance,S.model C E.connection,
    arithmetic E C D S hq hf,⟨identifies E C D S⟩⟩

structure Claims : Prop where
  projective : ∀ {R M : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {n : ℕ},
    Coframe.Coordinates ℂ R (Fin n) → FormalConnection.Flat R M → Module.Projective R M
  extendsOpen : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
    {r : ℕ} {F : FormalConnection.Flat B (Fin r → B)} {q : A},
    ApparentLattice.Extension F q → ∀ [IsLocalization.Away q B] {n k : ℕ}
    (_ : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin k))
    [Smooth (space A).hom] [Algebra.Smooth ℂ A] [IsDomain A] [Smooth (space B).hom],
    q ≠ 0 → WeylKatz.Bundle.Global (model D F) →
    ∃ (M : (space A).left.Modules) (_ : SheafOfModules.IsLocallyFree M)
      (_ : SheafOfModules.IsFiniteType M) (G : Connection M),
        WeylKatz.Bundle.Global G ∧ Nonempty (ArithmeticPullback.Identifies (model D F) G id (base A B))

theorem verified : Claims where
  projective D F := projective D F
  extendsOpen := @sheafComparison

end SharpPeriods.TensorConnection
