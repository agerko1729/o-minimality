# Canonical comparison on a smooth Betti stratum

`SharpPeriods.MixedGlobal.verified : Claims` specializes filtered and derived comparison to the algebraic connection `GeometricGlobal.image P d`. The input consists of a relative pair with a stable Betti system, a regular-singular image of that system, a specified algebraic bifiltration, and specified graded Hodge structures satisfying the polarization and flatness laws. The canonical connection acquires the same mixed data.

The unique algebraic isomorphism respects the full left differential action, the integral lattice, and the analytic de Rham and cohomology sheaf maps, including their common shifts and the complexification of the rational comparison. For two preassigned bifiltrations, strictness is equivalent to equality of their Betti flags.

The proof uses [filtered comparison](../PeriodMixedComparison/README.md), [analytic comparison](../PeriodAnalyticComparison/README.md), and the [canonical image](../PeriodGeometricGlobal/README.md). The transport result is conditional on the supplied mixed data. It does not construct a mixed Hodge structure from a bare relative local system.
