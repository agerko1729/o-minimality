# Holonomic growth and direct image along one coordinate

The closed entry point is `SharpPeriods.AlgebraicBundleGrowth.verified : SharpPeriods.AlgebraicBundleGrowth.Claims`. A Weyl action consists of commuting coordinate multiplications and commuting differentiations with their usual cross commutators. `Weyl.Holonomic` uses the growth definition for n pairs of operators. There must be an exhaustive filtration by finite-dimensional spaces, with dimension at most C(k+1)ⁿ at level k and with each operator raising the level by at most one.

## Growth and direct image

- `Bernstein` separates bounded products of operators on a finite level by taking commutators. On a filtration with nonzero level zero, level 4nk has dimension at least (k+1)ⁿ.
- `Weyl` applies this inequality to intervals in the lattice of stable subspaces. It gives the length bound C(1+4n)ⁿ and finite generation of every stable subspace.
- `Projection` constructs both cohomology spaces of the one-variable relative de Rham complex, the kernel and cokernel of differentiation. Independent coordinate powers on the kernel lower the degree of its growth by one. Averaging the rank-nullity inequalities on the interval from k to 2k+1 gives the same drop for the cokernel. Both cohomology spaces carry the operators in the remaining variables.

## Input and generic fiber

- `FirstOrder` uses finite generation over a polynomial ring to obtain an explicit filtration by degree. A finite set of first-order operators raises degree by a common bounded amount.
- `Affine` uses Noether normalization and a bound on the Krull dimension. The latter follows for smooth coordinate rings from quasi-finiteness of the étale parameter map. For a finite module with the given flat connection, its coordinate operators are holonomic. This includes the structure sheaf.
- `Generic` bounds the size of every independent family by adjoining a cube of independent monomials. `Affine.generic` gives finite rank over the fraction field and `Affine.generated` gives finite generation by the algebraic coordinate derivations.

The only characteristic assumption in the direct-image argument is characteristic zero. This group constructs the algebraic cohomology for one projection. A geometric comparison with singular cohomology, integrality of a comparison lattice and regularity along curves are separate assertions.
