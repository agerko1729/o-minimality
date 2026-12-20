# Differential lattices as flat sheaves

[`verified`](Theorem.lean) states projectivity and the extension on a principal open. A lattice consists of a finite module with a flat connection and a specified horizontal identification of its localization with the original free module.

- [Projective](Projective.lean) applies the Euler operator argument at maximal ideals to the connection on the tensor product. Finite presentation gives projectivity over the original ring.
- [Split](Split.lean) and [Model](Model.lean) split an idempotent on a free sheaf, compute its sections, and glue the scalar extensions of the connection on affine opens.
- [Compare](Compare.lean) and [Arithmetic](Arithmetic.lean) identify the fibers and all their commuting derivatives over the principal open. The generic point of every chart tests global nilpotence.
- [Values](Values.lean) and [Horizontal](Horizontal.lean) identify horizontal covectors and their evaluations on lattice sections. Clearing denominators proves preservation of parallel transport.

The input on the smaller open is global nilpotence. No prior regularity on the larger base is required.
