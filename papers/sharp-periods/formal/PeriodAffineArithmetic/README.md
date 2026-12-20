# Arithmetic comparison on affine charts

`SharpPeriods.AffineArithmetic.verified` tests an algebraic connection on a smooth complex scheme against arithmetic realizations over a cover of a dense open. The target connection is assumed regular singular on the scheme. Each comparison is an isomorphism of the local solutions on the spectrum of a chart ring. The arithmetic realization and the comparison can vary from chart to chart and need no gluing data. The conclusion is global nilpotence, rational exponents and definable frames on the entire scheme.

* `Coframe` moves a flat module to a given free basis and identifies its matrix.
* `Valuation` computes derivatives and the Euler operator at every field-valued point of an affine model. It proves that the regularity and rational-exponent tests for its sheaf are exactly the valuative tests for the coordinate matrices.
* `Restriction` obtains an integral model in the chart ring from an arithmetic sheaf on its spectrum. It uses simultaneous divisibility across the generic components.
* `Theorem` applies algebraization to the local comparisons and the dense open criterion to the target.

The existence of a regular-singular realization over the whole scheme is an input here.
