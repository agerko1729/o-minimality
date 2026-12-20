# Three filtrations at a puncture

The closed target is `SharpPeriods.BoundaryCompatibility.verified` of type `Claims`. It applies to both filtered extensions constructed in `PeriodBoundaryFiltered`. The third filtration is the restriction of the original flat weight spaces to the chosen differential extension.

* `Joint` proves that the boundary freeness test gives simultaneous Hodge and weight lifts of every specialized class. It includes the exceptional index zero of the intermediate extension. At negative indices, the normal derivative propagates the joint lifting property.
* `Exact` proves that compatibility of all the specialization maps is equivalent to distributivity with respect to V-steps. For each triple of submodules a relation with zero sum decomposes into differences of elements of the three pairwise intersections. The kernel of that latter presentation is the diagonal triple intersection. This is the subobject compatibility criterion of [Saito, Appendix C](https://arxiv.org/pdf/1605.00435).
* `Theorem` shows that in the localization filtered generation commutes with restriction to any original weight step when C1 holds. In the intermediate extension it does so exactly when the nilpotent image on grade one satisfies
  \[
  N(F^{p+1}\cap W_i)=N(F^{p+1})\cap W_i
  \]
  for all \(p\). Here the flags denote the nearby flags. The equivalence isolates the obstruction at the exceptional grade.

For every accepted realization and every represented meromorphic disc, C1 is equivalent to the three-submodule exactness test on either extension. Adding the unique relative monodromy filtration on each V-grade gives the two boundary tests together. To detect them on the whole base it suffices to test algebraic arcs. This argument uses the original horizontal weights and does not construct the shifted mixed Hodge weights of an open direct image.
