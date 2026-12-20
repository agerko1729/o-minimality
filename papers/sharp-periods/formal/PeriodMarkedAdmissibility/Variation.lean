module

public import PeriodMarkedAdmissibility.Steps

@[expose] public section

/-!
# Both boundary conditions on the mixed geometric variation
-/

noncomputable section

namespace SharpPeriods.MarkedAdmissibility

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)


variable {d : ℤ} (D : PerversePeriods.Realization (pair M) d)

theorem admissible : MixedFlags.Accepted (system M) D ∧ BoundaryMixed.Both (system M) D :=
  LogarithmicFlags.tate _ (weights M) (MarkedVariation.bounded M) a (MarkedVariation.cuts M)
    (basis M) D (adapted M) (narrow M)

theorem every {c : ℝ} (f : C(RelativeBetti.Monodromy.punctured c,Pt B)) :
    BoundaryMixed.Passes (system M) D f := by
  refine ⟨fun J g _ => (adapted M).covered D J (admissible M D).1 g,?_⟩
  change AdmissibleBetti.All f (W M) (TateVariation.centers a)
  rw [MarkedVariation.centers]
  exact fun _ γ => MarkedScheme.admissible M (γ.map f.continuous)


end SharpPeriods.MarkedAdmissibility
