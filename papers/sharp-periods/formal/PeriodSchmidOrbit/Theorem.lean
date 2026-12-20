module

public import PeriodSchmidOrbit.Homogeneous

@[expose] public section

/-!
# Opposition for the rescaled limit orbit on each monodromy grade
-/

noncomputable section

namespace SharpPeriods.SchmidOrbit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
variable {n : ℕ} (P : Pieces r n) {D Z : Mat r}



structure Claims : Prop where
  exponential : ∀ {r : ℕ} {D Z : Mat r},Lowers D Z → IsNilpotent Z →
    grade D Z * exp Z=exp Z * D
  opposition : ∀ {r n : ℕ} {P : Pieces r n} {Q D Z : Mat r},Orbit P Q D Z → ∀ k p : ℤ,
    IsCompl ((P.top p).comap (lift D Z k)) ((P.bottom (p-k)).comap (lift D (-Z) k))

theorem verified : Claims := ⟨conjugate,fun h k => (h.piece k).opposed⟩


end SharpPeriods.SchmidOrbit
