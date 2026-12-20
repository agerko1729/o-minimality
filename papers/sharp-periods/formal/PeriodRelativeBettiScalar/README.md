# Rational relative singular cohomology

The main theorem is `SharpPeriods.RelativeBetti.Scalar.verified`.
It concerns the actual homology of the dual relative singular chain complex, with rational, integral and complex coefficients. Evaluation against integral cycles determines the comparison map. For every pair with finitely generated integral homology in degree (k), extension of scalars from rational to complex cohomology in that degree is an isomorphism. The integral lattice spans exactly the rational structure. Finite generation in the preceding degree ensures that the kernel of the map from integral cohomology is its torsion subgroup.

The comparison is natural in continuous maps of pairs. `onCo` and `post_generator` give the coefficient maps on individual singular simplices. `post_cls` identifies their action on actual cocycles with the maps defined by evaluation. A chosen rational-linear retraction of the inclusion of the rationals in the complex numbers is used for auxiliary splitting arguments. The comparison from rational to complex cohomology does not depend on that choice.
