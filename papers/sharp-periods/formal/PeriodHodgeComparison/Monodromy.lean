module

public import PeriodHodgeComparison.Frame
public import PeriodHodgeSystem.Charts

@[expose] public section

/-!
# Local quasi-unipotence for an algebraic bundle compared with a Betti system
-/

noncomputable section

open Set Filter Matrix SharpPeriods.Exponential AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.HodgeComparison

open AlgebraicBundle
open scoped Schemes
open Hodge (Vec Germs)

variable {X : Schemes.Space} {M : X.left.Modules}

variable {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {F : Connection M} {A : Germs V}
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

/-- Local assumptions on the base suffice for every analytic disc
transport of the actual dual connection. The weight and lattice
conditions are on the Betti system itself. -/
theorem Comparison.quasi (C : Comparison A F) {l : ℕ} (G : Hodge.Variation A Curve l)
    (L : Hodge.LatticeSystem A) {r : ℕ} {N : Mat r} (Y : DiscTransport F N) : QuasiUnipotent N :=
  Hodge.transpose_quasi (G.quasi (C.cover Y) (fun z h => curve_continuous (Y.analytic z h))
    Y.analytic (C.cover_flat Y) L)

theorem Comparison.of_charts (C : Comparison A F) {l : ℕ} (G : Hodge.MixedSystem A Curve l)
    (L : Hodge.LatticeSystem A) {r : ℕ} {N : Mat r} (Y : DiscTransport F N) : QuasiUnipotent N :=
  C.quasi (G.variation (fun _ _ => curve_continuous)) L Y

end SharpPeriods.HodgeComparison
