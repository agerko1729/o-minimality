module

public import PeriodSchmidScale.Opposition

@[expose] public section

/-!
# The filtered conclusion of the Hodge metric rescaling argument
-/

noncomputable section

namespace SharpPeriods.SchmidScale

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
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


structure Claims : Prop where
  rank : ∀ {r : ℕ} (d : Fin r → ℤ) (X : Submodule ℂ (Vec r)) (k : ℤ),
    SchmidScale.rank (graded d X ⊓ weight d k)=SchmidScale.rank (X ⊓ weight d k)
  limit : ∀ {r n : ℕ} {d : Fin r → ℤ} {N Q : Mat r} {P : ℝ → Pieces r n} {U : Pieces r n}
    {X Y : Flag r},Input d N Q P X Y → ∀ {l : Filter ℝ} [l.NeBot],l≤atTop →
    Projects (l := l) d P U → Tendsto (fun t => form d t Q) l (𝓝 (dualForm d Q)) →
    (dualForm d Q * U.J).PosDef → Adjoint (dualForm d Q) U.G U.G → Limit d N Q U X Y
  opposed : ∀ {r n : ℕ} {d : Fin r → ℤ} {N Q : Mat r} {U : Pieces r n} {X Y : Flag r},
    Limit d N Q U X Y → ∀ k p,Pair (X p) (Y (p-k)) (weight d (k-1)) (weight d k)

theorem verified : Claims := ⟨filtered_rank,fun h => h.limit,fun h => h.opposed⟩


end SharpPeriods.SchmidScale
