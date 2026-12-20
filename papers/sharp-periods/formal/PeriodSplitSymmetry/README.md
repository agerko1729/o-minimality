# Geometric symmetries and rational splitting

[Theorem](Theorem.lean) proves that a weight step of a rational mixed Hodge structure splits when it is the kernel of a mixed endomorphism. The complementary space is its image. The canonical projection preserves the Hodge filtration by strictness. Rational lifts through the square of the endomorphism prove rationality. [Morphisms](Morphisms.lean) and [Subquotient](Subquotient.lean) give functoriality and inheritance across injections and surjections.

For an algebraic pair with pure ambient and marked cohomology, the lower weight is the kernel of forgetting the marking. [Cycle](Cycle.lean) proves that any pair map fixing the marking pointwise acts trivially on this kernel in every degree. [Geometric](Geometric.lean) proves splitting if the corresponding absolute operator has no fixed vectors on the image of relative cohomology. The result also applies to a finite marked set, independently of a scheme structure on that set.
