# Dense-open testing and finite jets

`SharpPeriods.BoundaryDense.verified : SharpPeriods.BoundaryDense.Claims` is the closed target. It concerns an accepted smooth mixed realization with the prescribed graded-polarizable flags of a geometric pair.

* In any integral affine bundle chart, the limiting Hodge and weight flags and the logarithmic residue in a fixed unipotent frame survive every sufficiently high-order meromorphic perturbation of the coordinates. `Agreement` keeps the ramification degree and meromorphic gauge unchanged. It includes equivalences of both admissibility tests for the two germs.
* `outside` realizes these same data on an algebraic arc avoiding any prescribed nonzero equation on the chart.
* `criterion` tests each of the two conditions on algebraic arcs in an arbitrary Zariski dense open of the base. Membership means eventual membership on the punctured disc, as shown by `located`.
* `dominant` applies the normal-crossings criterion of `PeriodBoundaryOverlap` to a quasi-compact dominant morphism locally of finite presentation from a new stratum. `over_dense` more generally takes a morphism locally of finite type whose image contains a dense open.

## Proof

`Approximation` finds a nonzero polynomial in the differential coordinates divisible, after evaluation, by a prescribed nonzero function. The coordinate functions make the function field algebraic over the field they generate. A polynomial cannot vanish on a product of infinite sets in the meromorphic field. The implicit motion theorem therefore perturbs the coordinate functions by arbitrarily high powers of the parameter and moves the germ away from the closed subset.

`Stability` proves constant individual and joint ranks on each integral chart, using opposedness on the weight grades. These ranks persist on meromorphic field points. In a fixed unipotent frame, the limit of a subspace is unchanged by sufficiently close perturbations of the generators if the rank stays fixed. The transformed logarithmic matrix stays integral and has exactly the same reduction.

`Jets` uses the bounded filtration to obtain simultaneous agreement for all steps. An algebraic approximation after the initial displacement still avoids the closed subset. `Theorem` changes to integral charts, uses the scheme image test of `PeriodBoundaryPuiseux` and applies Chevalley's theorem for dominant morphisms.

The jet order depends on the germ, chosen coordinates and frame. The theorem gives no uniform numerical bound. For a compactification criterion one must still provide the logarithmic charts and their separate extended flag steps.
