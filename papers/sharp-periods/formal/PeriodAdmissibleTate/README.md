# Boundary monodromy for mixed Hodge–Tate data

Take parallel rational weights and rational graded polarizations on
the relative cohomology of an algebraic pair. If the grades are of
type `(p,p)` and the weight labels are distinct even integers,
[Diagonal](Diagonal.lean) proves existence of the relative monodromy
filtration at every meromorphic puncture. Over both coefficient
fields it is the original weight filtration, indexed by the labels.
There is no splitting hypothesis on the extension.

The argument also applies to an individual geometric loop preserving
the pure decomposition of each grade. [Isometry](Isometry.lean) uses
positivity separately on each summand to kill a unipotent graded
isometry. [Finite](Finite.lean) applies this to a uniform power of
the geometric transport. [Spaced](Spaced.lean) gives the exact
weight-drop test, including when the labels are adjacent.

The closed declaration is `SharpPeriods.AdmissibleTate.verified`.
This proves the relative monodromy condition. Extension of the
Hodge filtration and freeness of the double grades are separate.
