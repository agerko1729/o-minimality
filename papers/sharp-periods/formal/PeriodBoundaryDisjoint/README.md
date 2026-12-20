# Relative cohomology of disjoint marked components

The closed certificate is `SharpPeriods.BoundaryDisjoint.verified : SharpPeriods.BoundaryDisjoint.Claims`. `Pieces` describes a finite disjoint decomposition with a continuous discrete label. The retraction for each component sends the other components into its marked part. A choice of one marked point in each part suffices for that requirement.

`Chains` checks the decomposition of the identity on the generators of the ordinary relative singular chain complex. Each singular simplex has a single component label. The proof works over every commutative coefficient ring and gives the corresponding identity in all homological degrees.

`Theorem` constructs the linear isomorphism from relative complex cohomology to the product over the components by actual restriction, with inverse the sum of pullbacks by the retractions. It detects the integral Betti lattice precisely. Two further lemmas assemble neighborhood deformations and properness from finitely many component maps.
