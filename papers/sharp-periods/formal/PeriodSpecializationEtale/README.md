# Smooth graph restrictions

[`SharpPeriods.SpecializationEtale.verified : Claims`](Theorem.lean)
has three parts.

1. On a smooth algebra over a field, coordinates with dual derivations
   whose differentials span the cotangent module give an étale map to
   affine space. [Coordinates](Coordinates.lean) proves this using
   the Jacobi–Zariski sequence.
2. Given a map from any smooth affine variety to a smooth chart with
   such an exact coframe, the graph inside the product is obtained by
   exactly one principal hypersurface per coordinate, followed by one
   principal open restriction. [Sequence](Sequence.lean) works in
   characteristic zero and requires no dominance of the map.
3. Each tangent vector field on such a hypersurface lifts to an
   ambient vector field annihilating the defining equation.

[Frame](Frame.lean) transports exact differential bases by étale maps
and base change. At each step, subtract the specified value of the
first relative coordinate. Its dual derivative takes the equation to
one. [Cartier](Cartier.lean) proves the equation is a non-zero-divisor
by stabilizing the sequence of kernels of its powers. [Cut](Cut.lean)
corrects an infinitesimal lift in the normal direction and proves
smoothness. [Face](Face.lean) keeps the remaining exact coframe.
With no coordinates left, [Section](Section.lean) splits the
unramified section by projectivity and identifies it as localization
at one element. This last restriction isolates the desired branch
even when several points have the same coordinate values.
