# Symmetry of the limiting Hodge numbers

[The theorem](Theorem.lean) assumes opposition on the monodromy grades of each original weight and the relative Lefschetz isomorphisms. It proves numerical symmetry on each original weight c. With a real structure the dimensions of the filtered subspaces at p and c + 1 − p add up to the dimension of that weight grade.

[Lefschetz](Lefschetz.lean) proves equality of the filtered ranks across opposite monodromy grades, with the Tate index shift. [Symmetry](Symmetry.lean) sums these equalities over intervals symmetric about the original center. [Conjugate](Conjugate.lean) identifies the dimensions for the two flags using the integral lattice.

The Hodge numbers are symmetric even when the limiting filtration on an entire original grade is mixed.
