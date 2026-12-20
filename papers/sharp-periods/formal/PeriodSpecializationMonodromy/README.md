# Relative monodromy on algebraic specialization grades

`SharpPeriods.SpecializationMonodromy.verified` constructs the unique relative monodromy filtration on every rational grade of the graph module for a smooth realization with specified graded-polarizable mixed data. It allows every nondecreasing assignment of integer centers to the initial weights, including the different shifts for nearby and vanishing cycles. The grade, its tangential connection and the operator N are the explicit ones in `SpecializationPiece`.

`Weights` descends the algebraic weight projections to the specialization grade. They commute with N and preserve the induced Hodge steps. Thus taking the joint Hodge and weight step commutes with passing to the grade.

`Operators` proves tangential transversality, the normal operator shifts and the positive-index filtered isomorphisms. The induced Hodge steps are exhaustive, eventually zero and finitely generated over the ring.

`Monodromy` applies the relative monodromy theorem to the induced weights. The relative filtration is horizontal and compatible with the weight and Hodge steps. The adjacent normal arrows preserve the relative filtrations for the same choice of centers.

These filtrations are on algebraic differential modules. The results do not construct mixed Hodge modules on their singular supports or compare them with topological nearby cycles.
