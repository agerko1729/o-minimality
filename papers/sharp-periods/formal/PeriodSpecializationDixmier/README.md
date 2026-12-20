# Resolvents and algebraicity on holonomic modules

`SharpPeriods.SpecializationDixmier.verified : Claims` works
over an uncountable algebraically closed field.

* `spectrum` concerns an arbitrary linear operator on a nonzero
  space exhausted by countably many finite-dimensional subspaces.
  Some scalar translate of the operator has a nonzero kernel or
  a nonzero cokernel. The proof bounds the set of possible
  resolvents of a fixed nonzero vector in each finite-dimensional
  step by a finite set of eigenvalues.
* `annihilator` applies in characteristic zero to an endomorphism
  commuting with the Weyl action on a holonomic module. Finite
  length makes an injective endomorphism surjective. Apply the
  spectrum result on the successive nonzero images of products
  of scalar translates. Each new root strictly enlarges the
  kernel, giving a split annihilator whose roots are eigenvalues.

This argument is purely algebraic. It requires no choice of
topology on the Weyl module.
