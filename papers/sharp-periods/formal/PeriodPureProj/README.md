# The projective line as an actual smooth proper complex scheme

The declaration `SharpPeriods.PureProj.verified` in [PeriodPureProj.lean](../PeriodPureProj.lean) proves the absolute Hodge assertion for the Proj of the polynomial algebra in two degree-one variables. The theorem also applies to any smooth separated family whose ambient fiber is isomorphic to this scheme and whose relative part at that point is empty.

* `Scheme` gives the open immersion of the affine ratio ring of each basic chart, using [the homogeneous localization comparison](../PeriodProj/Naturality.lean). The compatibility proof adapts [SmoothProjective.Geometry](../PeriodSmoothProjective/Geometry.lean) to the original homogeneous generators.
* `Proper` proves that every standard grading of a nonzero finite-type complex algebra has proper structure map. Its degree-zero subring is isomorphic to ℂ.
* `Atlas`, `Normal` and `Laurent` give the general ratio and overlap lemmas. `Pivots` and `Overlap` identify the two charts with polynomial rings and the intersection with the Laurent ring. The restriction maps send the affine coordinates to mutually inverse elements.
* `Line` constructs the cover, verifies smoothness and properness, and proves that the canonical ordinary form filtration on actual singular cohomology is strictly filtered and of Tate type in all degrees. Integral polarizations exist. The real structure is the one from integral cycles.

The result for the projective line requires no cohomology, filtration, comparison or polarization data. The group does not identify a distinguished cup-product polarization.
