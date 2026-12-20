module

public import PeriodAlgebraicBundle.Disc
public import PeriodAlgebraicBundle.Traits
public import PeriodCurveTest.Monodromy

@[expose] public section

/-! # Regular singularity and analytic quasi-unipotence imply definability -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle

open AlgebraicGeometry
open scoped AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)

/-- A monodromy test intrinsic to the analytic local system. -/
def Quasi (F : Connection M) : Prop :=
  ∀ r (N : Exponential.Mat r), Nonempty (DiscTransport F N) → Exponential.QuasiUnipotent N

theorem RegularSingular.rational (h : RegularSingular F) (hq : Quasi F) : Rational F :=
  (rational_iff F).mpr fun C => ((singular_iff F).mp h C).test (Arc.monodromy C F hq)

theorem RegularSingular.frames (h : RegularSingular F) (hq : Quasi F) : DefinableFrames F :=
  Rational.frames F (RegularSingular.rational F h hq)

end SharpPeriods.AlgebraicBundle
