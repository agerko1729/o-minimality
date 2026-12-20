# Rational Euler spectra in arbitrary dimension

`SpecializationEuler.rational` applies to a Weyl module over an uncountable algebraically closed field of characteristic zero. It needs the arithmetic criterion and an exhaustion by countably many finite-dimensional spaces. Every eigenvalue of every coordinate Euler operator is then rational.

* `Coordinates` transports the arithmetic criterion through permutations and translations.
* `Block` isolates the submodule with irrational generalized spectrum. Its stability uses the integral shifts of the Euler operator under normal multiplication and differentiation.
* `Theorem` cuts a transverse coordinate by a scalar chosen by the resolvent argument in `SpecializationDixmier`. Both the kernel and cokernel inherit the arithmetic criterion and the irrational block. On the last line `SpecializationKummer.rational` excludes that block.

The theorem constrains actual eigenvalues. Existence of an annihilating polynomial for an Euler operator on a graded module requires additional arguments. The closed statement is `SpecializationEuler.verified`.
