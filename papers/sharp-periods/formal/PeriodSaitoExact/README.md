# Exactness of the mixed limit

`Data` consists of a lattice, a nilpotent candidate, original weights and a specialized Hodge flag. The total Hodge degree agrees with the original weight degree. `Limit` asks for the mixed Hodge structure with that Hodge flag and the relative monodromy weights, in which every original weight step is a substructure.

For a rational morphism respecting the three inputs, `verified` proves the following statements.

- When both limits exist, the morphism is strict on simultaneous intersections of the original weights, monodromy weights, and either Hodge flag. Its kernel and image satisfy the subobject criterion of [MonodromyDegree](../PeriodMonodromyDegree/README.md).
- For an injection, a limit on the target gives a unique limit on the source, with all three filtrations pulled back.
- For a surjection, a limit on the source gives a unique limit on the target, with all three filtrations projected.

The hypotheses require preservation of the original weights and specialized Hodge flags. Strictness and the resulting equalities of ranks are conclusions. The rational lattices of the two spaces need not be integrally isomorphic.
