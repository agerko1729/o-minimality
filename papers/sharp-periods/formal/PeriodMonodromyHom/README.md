# Rigidity of mixed morphisms under unipotent monodromy

[Theorem](Theorem.lean) treats a class of rational mixed Hodge morphisms closed under the difference of simultaneous conjugation and identity. Suppose both operators are unipotent. On each weight grade an invariant Hodge subspace must admit an invariant complement. [Polarized](Polarized.lean) constructs it by orthogonality whenever the operator preserves the polarization and the subspace respects the Hodge decomposition.

[Unipotent](Unipotent.lean) makes the difference operator on Hom nilpotent. A final nonzero difference would be equivariant. On each grade, an equivariant partial inverse could then be constructed by splitting its kernel and image. The [trace](Trace.lean) of the composite would be its rank and would also vanish by conjugation invariance. The difference must therefore lower weight, so strictness makes it zero. The argument uses no splitting of the mixed structures.
