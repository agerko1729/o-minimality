# Arithmetic origin of an ordinary affine node

`SharpPeriods.AlgebraicBundleNode.verified` proves the closed proposition
`SharpPeriods.AlgebraicBundleNode.Claims`.

* `Images` iterates integration and restriction along distinct Weyl
  coordinates. Applying this to a Jacobian residue produces a
  differential submodule of the chart ring with polynomial growth
  and the integral Frobenius criterion.
* `Model` adds the relative directions one by one. The map from
  the new terms to actual alternating forms is injective and
  commutes with the differential, the base coordinates and the
  horizontal fields. Clearing a polynomial denominator on the base
  puts any relative form in the image.
* `Comparison` takes a linear quotient of the closed forms that
  annihilates boundaries and carries the coefficientwise horizontal
  derivative into the given connection. Multiplication by a
  denominator on the base preserves closedness. Consequently the
  map on cohomology generates the quotient over the function field.
  `generic` constructs that generating horizontal map from an
  arithmetic Weyl module over the complex numbers. `arithmetic`
  proves global nilpotence in every basis.

The node can be any ordinary smooth affine presentation over a finite
extension of the complex rational function field. No projectivity
or regularity test is required. The comparison proved here is with
actual algebraic forms and their horizontal quotient. Identifying
the resulting classes with ordinary singular cohomology is a
separate problem.
