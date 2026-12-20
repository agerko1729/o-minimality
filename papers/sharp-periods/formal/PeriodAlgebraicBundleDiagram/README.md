# Smooth affine diagrams

`SharpPeriods.AlgebraicBundleDiagram.verified` proves both assertions of `Claims`. A `Rings K G` diagram consists of algebras over the complex base algebra K, with arrows of the finite shape G. Two-step compositions cancel in the free complex vector space on algebra maps. The topology on the complex points is the ordinary pointwise topology.

* `Rings.lean` constructs the relative and absolute Kähler complexes, with signed vertical differential and the weighted sum of pullbacks. Over a smooth affine coordinate base, relative smoothness implies Weyl holonomicity and the integral center criterion on cohomology.
* `Comparison.lean` integrates absolute forms against semialgebraic simplices and compares to arbitrary singular cochains. The filtered comparison argument works for any finite diagram of smooth affine complex algebras.
* `Grade.lean` restricts comparison and the Gauss–Manin action to the cohomology of any specified total degree. The degree includes the level of the node.
* `Dual.lean` identifies the degree-k part of ordinary cochain cohomology with the linear dual of degree-k homology. Its formula evaluates on the total singular cycle. It respects continuous maps of diagrams.

`Rings.perfect` combines these results into a bijection to the dual of `Diagram.System.Betti k`. Absolute smoothness suffices for this statement. No finite-generation assumption on the singular chains is needed. The specialization of the relative complex to individual base points is a separate question.
