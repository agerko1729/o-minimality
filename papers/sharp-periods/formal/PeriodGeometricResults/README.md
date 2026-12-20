# Checking the geometric comparison

Start with [Theorem 1.1](../PeriodTheorem11.lean) and the
[mathematical scope of the proof](../../../../docs/SharpPeriods.md#geometric-periods).
The [combined supplement](../PeriodResults.lean) imports the
theorem and all six groups below. Each field of a group is a named
closed proposition, with its proof given in the second part of the
same file.

| Group | What it checks |
| --- | --- |
| [Generators](Generators.lean) | The regular realization of the rational perverse layer, scalar graphs, smooth absolute and mixed period languages, integration and sharp bounds |
| [Comparison](Comparison.lean) | The analytic de Rham complex, strict comparison, rational weight and Hodge structures, algebraization along arcs and the equivalence on a smooth stratum |
| [Betti](Betti.lean) | Relative cohomology, perverse layers, all-degree stratification, base change, exact sequences and geometric monodromy |
| [Bundles](Bundles.lean) | Flat connections, the left differential action, intrinsic relative forms, smooth diagrams and integration |
| [Arithmetic](Arithmetic.lean) | Curve tests, global nilpotence, algebraization, regularity and monodromy |
| [Specializations](Specializations.lean) | Filtrations for specialization, monodromy and comparison with nearby cycles along transverse equations |

The final lines of the [target list](../targets.txt) specify both
the proof names and the expected proposition names. Bundling
the smaller statements lets one export contain all their proof
bodies within the Windows command-line limit. The list also names
Theorem 1.1 and the main comparisons individually.

The [audit](../../../../scripts/AuditAdditions.lean) checks the
import graph and dependencies of **every** declaration, including
helpers outside the targets. The [verification record](../../../../docs/SharpPeriods.md#verification)
gives the separate kernel checks and export digest.
