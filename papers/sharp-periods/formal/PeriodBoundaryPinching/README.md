# Moving pinched curves

The closed certificate `SharpPeriods.BoundaryPinching.verified : SharpPeriods.BoundaryPinching.Claims` concerns relative singular homology of actual pairs. Its input consists of a moving punctured line, finitely many distinct continuously varying marks, and a proper map on total spaces that is onto on each fiber. Different points can be identified only in the marked set. The collision pattern and the choice of surviving relative marks must be locally constant in the base. No prior triviality or cohomology comparison is required.

* `Maps` and `Products` restrict properness and descend a jointly continuous product chart through a quotient map. Joint continuity is proved in both directions.
* `Moving` constructs products both for the stated pair and for the enlarged relative locus containing the images of all marks. This proves stability for both.
* `Excision` descends a neighborhood deformation of the marks. Discreteness makes each marked track stationary, so the deformation respects point identifications. Integral relative excision gives an isomorphism for normalization of the enlarged pair in every degree.
* `Theorem` reverses that isomorphism, composes it with inclusion of the smaller marking and compares actual homology on pullbacks along arbitrary continuous paths. The transpose on cohomology carries integral classes to integral classes. In degree one it is onto, and its kernel annihilates every absolute loop on the normalization.

The argument allows the final relative locus to be empty. The auxiliary line marking has at least one member. This group is topological. Its kernel statement identifies the geometric weight-zero subspace needed for the mixed Tate quotient theorem.
