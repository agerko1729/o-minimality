# Gauss–Manin connections over a dense open subset

`SharpPeriods.AlgebraicBundleRealization.verified` proves the closed proposition `Claims`. Start with a finite complex-weighted diagram `S` of smooth affine complex algebras over a finite-type integral complex algebra `K`. The diagram maps satisfy the two-step cancellation identities. Choose a cohomological degree `k`.

* `dense` constructs one nonzero base element. Over every principal open defined by a multiple, the base is standard smooth and a Cartesian diagram of smooth relative algebras has a `Ready` basis. The basis specializes to a basis of fiber cohomology. The `Ready.row` equivalences are given by integration against ordinary total singular homology.
* `Operator` transports the Gauss–Manin operators from the selected degree to the free module. The derivative in any algebraic direction is the coordinate expansion. The product rule and bracket law make `connection A` a flat connection.
* `Transfer` computes derivatives after a change of base coordinates by the Jacobian. `Coordinates.principal` realizes any fraction-field coordinate system, including its coordinate vector fields, on a smaller principal open.
* `arithmetic` proves global nilpotence for the free connection in every admissible generic coordinate system. After localization the integral Weyl criterion for the relative diagram applies anew. Its map into the field module takes the specialized basis to a spanning set and respects the vector fields. `FreeConnection.Arithmetic.global` gives the corresponding sheaf statement.

The cohomology, basis, and differential operators in these statements come from the relative Kähler diagram. The identities for analytic transport are separate from this construction.
