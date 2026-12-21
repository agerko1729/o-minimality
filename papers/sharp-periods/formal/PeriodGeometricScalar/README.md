# Scalar period graphs

[Graphs](Graphs.lean) allows one algebraic section on an affine open and one complex output, in two real coordinates. [Domain](Domain.lean) identifies the semialgebraic domain with the corresponding points of the base. [`GeometricPeriods.From`](../PeriodGeometricPeriods/Branches.lean) requires agreement of scalar **values at endpoints**. On a lower-dimensional domain this can be weaker than agreement of ambient germs. The initial cycle need not return to itself around a loop.

[`verified`](Theorem.lean) proves that these generators give the same definable sets as arbitrary finite tuples of period values on semialgebraic parameter incidences. Even the scalar graphs of flat cycles on cells suffice. The proof partitions the base into contractible cells, continues a class on each cell and then partitions the incidence over that cell. On each piece the values agree with the pairing against a fixed flat class. Finite unions and coordinate projections recover the original graph.

The arity and degree-one labels in `language` select the generators. To obtain sharp graph costs, [`Common.Restricted`](../PeriodCommon/Restricted.lean) also requires an analytic expression bound. The [example for Proposition 2.3](../../checks/ScopeCheck.lean) supplies both types of evidence.
