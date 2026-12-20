# The simplicial weight filtration and the actual integration map

`SharpPeriods.DeligneColumns.verified` proves `Claims`.

For a diagram of pure complexes the weight filtration on cochains is by support in the higher diagram levels. `depth` is the sum of the levels, an upper bound used for finite indexing. The column of level r enters in cochain weight −r. In degree k its associated graded cohomology has weight k−r. This construction can also be used with entire Čech complexes as nodes.

For a diagram of smooth affine algebras, `integral` is a zigzag through the tame singular cochains. `integration` identifies its total comparison with the existing graded integration map. `weight_eqn` identifies the images of the column filtration by differential forms and by ordinary singular cochains. These comparisons need no purity hypotheses.

`total` derives a pair of opposed filtrations on each weight grade of the dual of diagram homology from purity and strictness on the nodes. The conjugation is constructed by conjugating the coefficients of the ordinary singular cochains and passing through the perfect pairing. The weight is determined by the support of cocycles. The Hodge flag is determined by filtered cocycles evaluated by integration.

A general noncompact smooth affine node need not carry a pure Hodge structure of weight equal to cohomological degree. The column filtration alone is appropriate when the hypotheses of `Purity` hold. General open nodes may have higher weights from poles on the boundary. `PeriodDeligneDiagram` allows such internal weight filtrations.
