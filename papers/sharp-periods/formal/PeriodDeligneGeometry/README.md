# Geometric comparison of mixed Hodge filtrations

`SharpPeriods.DeligneGeometry.verified` proves `Claims`.

`Mixed L` consists of an increasing rational filtration W, a decreasing filtration F, and opposition on the weight grades with the canonical conjugation of a full Betti lattice L. Both filtrations are indexed by all integers. `Mixed.pure` proves the usual pure opposition statement on each quotient with the conjugation of its induced lattice. `Mixed.Maps.joint` gives strictness simultaneously for both filtrations.

`Model` specifies a cochain computation in a given degree. A zigzag of comparison-compatible filtered cochain maps induces the same filtrations on the original lattice by `Model.Connected.agree`. The maps need only preserve the filtrations in one direction. The models can use different finite ranges of weight indices.

`Resolution` gives a criterion on a diagram computing the relative homology of a pair. It asks for a filtered comparison on the weight layers, stability of the Betti filtration under coefficient operations, and the strictness and opposition conditions on the graded pieces of the forms. The output `geometric` is a model on the actual scheme fiber. The weight is the image of the prescribed Betti subcomplex. The Hodge filtration is the image of the specified filtered forms. For the ordinary pure-column case, `ordinary`, `computes` and `evaluates` derive the comparison from integration.

The criterion applies to singular fibers. It does not assert that a logarithmic compactification satisfying the criterion exists for every such fiber, that arbitrary presentations admit filtered common refinements, or that the resulting structure is graded-polarizable. It is a fiberwise theorem.
