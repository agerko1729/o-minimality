module

public import PeriodGeometricLanguage

@[expose] public section

/-!
# Theorem 1.1 for geometric periods

For a pair on a smooth stratum of complex dimension d, take perverse
cohomology in degree k + d of the relative rational direct image.
`PerversePeriods.canonical` constructs its regular left differential
module. It identifies the analytic de Rham complex with the
complexification of that perverse layer. `GeometricLanguage.verified`
proves equality of the individual scalar generators with those from
all regular realizations. The ordinary normalization, the affine
strata and the intrinsic scheme periods give the same definable sets.
-/

noncomputable section

namespace SharpPeriods

/-- The ordered real field expanded by single-valued scalar period
graphs on geometric Gauss–Manin strata. The generating sections are
algebraic. Only their scalar continuation has to be single-valued. -/
abbrev Rper := GeometricLanguage.periods

/-- Effective sharpness and cell decomposition. The same filtration
gives the graph and zero estimates for the three presentations and for
absolutely convergent semialgebraic parameter integrals. -/
def Theorem11 : Prop := LocalPeriods.LocalClass.Conclusion Rper

theorem theorem11 : Theorem11 := GeometricLanguage.verified.sharp

end SharpPeriods
