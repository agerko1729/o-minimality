module

public import PeriodSchmidPrimitive.Variation

@[expose] public section

/-!
# Polarization of each primitive limiting type of an arbitrary polarized period map
-/

noncomputable section

namespace SharpPeriods.SchmidPrimitive

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open SchmidOrbit (Keeps Lowers Orbit space)
variable {n : ℕ} {P : Pieces r n} {D Q Z : Mat r}

open SchmidScale (weight initial head part graded lift dualForm drops Flag)
variable {d : Fin r → ℤ} {X Y : Flag r} {k : ℕ} {p : ℤ} {x y : Vec r}


structure Claims : Prop where
  exponential : ∀ {r n : ℕ} {P : Pieces r n} {D Q Z : Mat r},Orbit P Q D Z →
    ∀ (k : ℕ) (p q : ℤ) (x y : Vec r),x∈locus P D Z k p → y∈locus P D Z k q →
      exp Z *ᵥ x∈pure P p ∧
      pair Q (exp Z *ᵥ x) (exp Z *ᵥ y)=coefficient k • pair Q x (Z^k *ᵥ y) ∧
      (p≠q → pair Q x (Z^k *ᵥ y)=0) ∧ (x≠0 → 0<(-1:ℝ)^p • pair Q x (Z^k *ᵥ x))
  variation : ∀ {r n : ℕ} {F : Hodge.Flag Hodge.upper r n} {N : Mat r} {d : Fin r → ℤ} {X Y : Flag r},
    SchmidPure.Deck F N → SchmidCoordinates.Lefschetz N d → IsNilpotent N →
      SchmidPure.LimitFlags F N X Y → Polarized d F.Q N X Y

theorem verified : Claims := ⟨fun h _ _ _ _ _ a b =>
  ⟨regular h a,pairing h a.1.1 b.1.1 b.1.2,separates h a b,polarizes h a⟩,polarized⟩


end SharpPeriods.SchmidPrimitive
