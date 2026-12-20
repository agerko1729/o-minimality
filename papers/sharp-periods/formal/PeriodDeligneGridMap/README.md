# Naturality through two diagram levels

`SharpPeriods.DeligneGridMap.verified : Claims` checks the comparison and the two filtrations. A link consists of algebraic maps between the affine terms of two grids, commuting both with the outer diagram and with the inner diagram. It can also change the diagram shapes, provided each node retains its level and incoming edges with their coefficients.

`characterized` determines the comparison by equating integration with tame restriction of the augmented ordinary cohomology class. `Link.natural` proves compatibility with pullback on the whole cohomology group. It uses smoothness and the resolution at each node, and works with arbitrary coordinate presentations. `Link.morphism` induces a morphism of mixed structures when the individual terms satisfy the purity hypotheses and the comparison with the target pair intertwines a rational cohomology map.
