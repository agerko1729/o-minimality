module

public import PeriodApparentLink
public import PeriodApparentPeriods
public import PeriodTensorConnection

@[expose] public section

/-!
# Extension of a relative Betti comparison on a smooth affine chart
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricAffine

open GeometricPeriods FreeConnection AlgebraicBundle
open scoped Schemes AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
  {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [IsDomain A]
    (j : space A ⟶ S) {n : ℕ} (C : Coframe.Coordinates ℂ A (Fin n))

def Realizes : Prop :=
  ∃ (M : (space A).left.Modules) (_ : SheafOfModules.IsLocallyFree M)
    (_ : SheafOfModules.IsFiniteType M) (F : Connection M),
    WeylKatz.Bundle.Global F ∧ Nonempty (ApparentPeriods.Link P (Schemes.along j) F)

variable [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
  [Algebra.FormallyEtale A B] [Algebra.Smooth ℂ B] (q : A) [IsLocalization.Away q B]
  {k r : ℕ} (D : Coframe.Coordinates ℂ B (Fin k)) (F : FormalConnection.Flat B (Fin r → B))

include C in
theorem extend (h : q ≠ 0)
    (e : ApparentPeriods.Link P (Schemes.along (ApparentFrames.inclusion A B ≫ j)) (model D F))
    (hf : WeylKatz.Bundle.Global (model D F)) : Realizes P j := by
  have hh : IsRegular q := IsRegular.of_ne_zero h
  obtain ⟨E⟩ := ApparentPeriods.lattice P q C D F j e hh hf
  obtain ⟨M,hl,ht,G,hg,⟨t⟩⟩ := TensorConnection.sheafComparison E C D h hf
  exact ⟨M,hl,ht,G,hg,ApparentLink.principal P q C j hh e t⟩

end SharpPeriods.GeometricAffine
