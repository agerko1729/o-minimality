module

public import PeriodHodge.Monodromy
public import PeriodHodge.LocalFrame
public import PeriodHodge.Fundamental
public import PeriodHodge.Gauge

@[expose] public section

/-!
# Monodromy and exponents of graded-polarizable variations
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

structure Claims : Prop where
  fundamental : ∀ {r} {A : ℂ → Mat r} {c},
    (∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.exp c → ∀ i j, AnalyticAt ℂ (fun t => A t i j) z) →
    Nonempty (Disc.LogSolution A c)
  residue : ∀ {r} {A : ℂ → Mat r} {c} (Y : Disc.LogSolution A c), ContinuousAt A 0 →
    Y.M.charpoly = (NormedSpace.exp (turn • A 0)).charpoly
  pure : ∀ {r n} (F : Pure upper r n) {M : Mat r}, Mᴴ * F.Q * M = F.Q →
    (∀ z ∈ upper, ∀ i ≤ n, M * F.P i (z+1) = F.P i z * M) → CircleSpectrum M
  mixed : ∀ {r l} {M : Mat r}, GradedPolarized M l → IntegralMatrix M → QuasiUnipotent M
  rational : ∀ {r l} {A : ℂ → Mat r} {c} (Y : Disc.LogSolution A c), ContinuousAt A 0 →
    GradedPolarized Y.Mᵀ l → IntegralMatrix Y.Mᵀ →
    ∃ q : List ℚ, q.length = r ∧ Lattice.factors (RingHom.id ℂ) (A 0) q = 0

theorem verified : Claims where
  fundamental := Disc.solution_on
  residue := Disc.LogSolution.charpoly
  pure F _ hq ht := F.circle hq ht
  mixed := GradedPolarized.quasi
  rational := exponents

end SharpPeriods.Hodge
