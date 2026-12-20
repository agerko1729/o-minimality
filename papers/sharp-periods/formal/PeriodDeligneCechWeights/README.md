# Computing weights on a relative affine cover

`SharpPeriods.DeligneCechWeights.verified` gives the exact image of the algebraic support filtration under integration in every degree of a closed pair of pure schemes. The row is zero on ambient intersections and one on marked intersections. Thus weight uses the relative cone degree, independently of the number of affine charts that occur in an intersection.

The proof regroups the complex into two rows and transports supported cocycles in both directions. It works on every affine cover and uses the unmarked purity and strictness hypotheses in `DeligneTerms.Pure` for both schemes.
