# Scalar period graphs

[Graphs](Graphs.lean) allows one algebraic section on an affine open and one complex output, in two real coordinates. [Domain](Domain.lean) identifies the semialgebraic domain with the corresponding points of the base. The scalar continuation is independent of the path. The initial cycle need not return to itself around a loop.

[`verified`](Theorem.lean) proves that these generators give the same definable sets as arbitrary finite tuples of period values on semialgebraic parameter incidences. Even the scalar graphs of flat cycles on cells suffice. The proof partitions the base into contractible cells, continues a class on each cell and then partitions the incidence over that cell. The output of a continued scalar germ agrees with a fixed flat reading on each piece. Finite unions and coordinate projections recover the original graph.
