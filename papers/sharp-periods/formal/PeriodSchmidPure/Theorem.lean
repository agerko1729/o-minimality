module

public import PeriodSchmidPure.Limit

@[expose] public section

/-!
# The one-variable graded limit theorem for polarized complex Hodge flags
-/

noncomputable section

namespace SharpPeriods.SchmidPure

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
open Hodge (Flag upper Pure)
open SchmidScale (weight)
variable {n : ℕ} (F : Flag upper r n) {z : ℂ} (hz : z∈upper)


structure Claims : Prop where
  limit : ∀ {r n : ℕ} {F : Flag upper r n} {N : Mat r} {d : Fin r → ℤ} {X Y : SchmidScale.Flag r},
    Deck F N → SchmidCoordinates.Lefschetz N d → IsNilpotent N → LimitFlags F N X Y →
      ∃ U : Pieces r (n+1),SchmidScale.Limit d (Complex.I • N) F.Q U X Y
  opposition : ∀ {r n : ℕ} {F : Flag upper r n} {N : Mat r} {d : Fin r → ℤ} {X Y : SchmidScale.Flag r},
    Deck F N → SchmidCoordinates.Lefschetz N d → IsNilpotent N → LimitFlags F N X Y →
      ∀ k p,SchmidScale.Pair (X p) (Y (p-k)) (weight d (k-1)) (weight d k)

theorem verified : Claims := ⟨rescaled,opposition⟩


end SharpPeriods.SchmidPure
