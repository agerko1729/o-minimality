# Algebraic base change of a local completed representative

`SharpPeriods.AlgebraicBundleActualChange.verified` follows a completed relative class on the **original family** through any morphism of locally finite type complex bases. The family map must be separated and locally of finite type and its marking must be closed. Neither base smoothness nor homological stability is required here.

`adapt` constructs the Cartesian map between nested affine diagrams, retaining its projection to the ambient scheme. `Adapted.square` proves commutativity on the actual topological pairs and `Adapted.pushes` on their singular homology. `Adapted.change` applies the induced maps of the algebraic diagrams to the cohomology class.

`around` provides such a representative around every scheme point of the new base above the domain of the section. `periods` proves equality of the original and restricted functionals under the canonical base-change isomorphism of the fiber homology. There is no claim here that arbitrary relative cohomology modules commute with base change.
