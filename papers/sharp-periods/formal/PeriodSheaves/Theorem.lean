module

public import PeriodSheaves.Modules
public import PeriodCoherent.Projective

@[expose] public section

/-!
# Projective finiteness for modules on normalized affine charts
-/

namespace SharpPeriods.Sheaves

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

open Koszul Coherent

theorem gradedFinite (ι A : Type) [LinearOrder ι] [Fintype ι] [CommRing A] [IsNoetherianRing A] :
    GradedFinite ι A := by
  intro M _ _ _ _ W h
  exact W.projective 0 h

variable {ι A : Type} [LinearOrder ι] [Fintype ι] [CommRing A] [IsNoetherianRing A]
  {V : Face ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]

theorem Sheaf.finite [∀ i, Module (Poly ι A) (V i)] [∀ i, IsScalarTower A (Poly ι A) (V i)]
    (F : Sheaf A V) (hv : Sheaf.FiniteType (A := A) (V := V)) : Gauss.finiteCohomology F.cech :=
  F.cohomology (gradedFinite ι A) hv

variable {R : Face ι → Type} [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)] {T : Space A R}
  [∀ i, Module (R i) (V i)] [∀ i, IsScalarTower A (R i) (V i)] [∀ i, Module.Finite (R i) (V i)]

theorem Space.Modules.finite (P : T.Modules V) (hq : T.Quotient) : Gauss.finiteCohomology P.cech :=
  P.cohomology (gradedFinite ι A) hq

/-- Coherent finiteness in the unaugmented Čech diagram of
a projective space or its closed subscheme. -/
structure Claims : Prop where
  sections : ∀ (ι A : Type) [LinearOrder ι] [Fintype ι] [CommRing A] [IsNoetherianRing A]
    (R V : Face ι → Type) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)] [∀ i, Module (R i) (V i)]
    [∀ i, IsScalarTower A (R i) (V i)] [∀ i, Module.Finite (R i) (V i)]
    (T : Space A R) (P : T.Modules V), T.Quotient → Gauss.finiteCohomology P.cech

theorem verified : Claims where
  sections _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P h := P.finite h

end
end SharpPeriods.Sheaves
