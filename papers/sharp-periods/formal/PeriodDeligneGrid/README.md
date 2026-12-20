# Mixed cohomology from affine presentations of pure nodes

`SharpPeriods.DeligneGrid.verified` applies to a finite diagram whose individual terms have compatible presentations by finite smooth affine diagrams of a common shape. The inner terms resolve absolute homology. This allows compact nonaffine varieties to be the terms in the outer diagram.

The proof builds the actual comparison by integration on each affine chart, restriction to tame singular simplices, and the augmentation from ordinary cochains. `Model.identifies` identifies the induced comparison on each outer node by its values on cycles, and `Model.real` identifies the induced conjugation with that from integral homology. The hypotheses in `Model.Criteria` are strictness of the ordinary form filtration inside each node and opposedness on that node's integrated cohomology. The outer diagram can represent a singular or relative object.

`Model.resolution` produces the filtered comparison used by `DeligneGeometry`. In degree $k$ the weight filtration truncates in the outer diagram level starting at $k-n$. The Hodge filtration truncates in form degree alone. The inner affine charts do not have to be pure. This theorem requires the presentations, the cohomological node conditions and a homological identification of the target for an application to a particular scheme pair.
