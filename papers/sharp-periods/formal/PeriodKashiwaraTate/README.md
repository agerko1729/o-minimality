# Admissibility and the mixed Hodge limit for Tate variations

[The theorem](Theorem.lean) concerns any accepted graded-polarizable rational variation of Hodge–Tate type on a smooth stable geometric pair. The original weights are even and all non-diagonal Hodge components of each grade vanish. On any meromorphic arc and in any unipotent chart, admissibility is equivalent to existence of the unique mixed Hodge limit with the original weight steps as mixed substructures. It is also equivalent to each original grade still having its single Hodge step at half its weight. No graded limit assumption is needed.

[Monodromy](Monodromy.lean) proves that the relative monodromy weights equal the original weights. [Ranks](Ranks.lean) uses local freeness to transport the vanishing of the higher Hodge steps to the limit. [Opposition](Opposition.lean) proves opposition of the induced flags. [Limit](Limit.lean) uses Hodge-number symmetry in the converse direction.

The quantifiers include any number of weight grades. Local freeness is a genuine condition on the extension. For [moving marked lines](../PeriodMarkedAdmissibility/README.md) the two tests hold unconditionally.
