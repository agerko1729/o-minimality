# Homogeneous twists on the projective cover

`SharpPeriods.PureTwists.verified` collects the Čech calculation for a standard polynomial grading. Let the number of coordinates be N. A direct sum of line bundles whose twists are strictly between −N and 0 has an exact Čech complex. For complex coefficients, classes in the untwisted scalar complex have representatives given by one common constant on the singleton opens and zero on the larger intersections.

[Vanishing](Vanishing.lean) clears denominators of a closed cochain and normalizes it one variable at a time. A surviving monomial would have all exponents less than the denominator exponent, and would occur on the full set of coordinates. Its prescribed total degree rules this out. The argument works over any commutative coefficient ring. Removing the augmentation leaves only the image of global homogeneous polynomials.

[Fractions](Fractions.lean) identifies localized rank-one sections with elements of the localized polynomial ring of prescribed weight. [Product](Product.lean) proves the multiplication rule, identifies weight zero with the ratio algebra and computes the weights of the coordinates and their inverses. [Restriction](Restriction.lean) proves that the identifications respect restriction to smaller opens, and identifies the contribution of the augmentation in weight zero.
