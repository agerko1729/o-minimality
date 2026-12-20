# Mixed systems from rational complex fibers

The closed certificate is `SharpPeriods.BoundaryPoints.verified : SharpPeriods.BoundaryPoints.Claims`.

Let A → R describe an affine family of finite type over ℂ, with finitely many ideals of R specifying closed markings. Assume that at **every complex point** of the base the reduced fiber is integral, its function field is a rational function field in one variable over ℂ, and each marking is a proper subset of the fiber. Singularity of the curve and nilpotents in the family are allowed. These are all the geometric hypotheses of `Test`.

`stratify` constructs a finite partition of the whole base into smooth affine locally closed strata satisfying the frontier condition. On each stratum the absolute pair and each marked relative pair are locally products. In degree one they have rational graded-polarizable mixed systems of weights 0 and 2 with algebraic filtration bundles in every regular perverse realization. Both disc conditions hold. A rational normalization chart exists in each fiber, and the two flags agree with the independently constructed flags for **every** such chart. No flag data, moving normalization, pole labels or chosen monodromy are inputs. `many` works simultaneously for a finite family over a common scheme and allows additional selectable stratum conditions.

The proof transports the rational function field and marking ideals across the semilinear ring isomorphism of `PeriodBoundaryLefschetz`. It then uses the simultaneous induction of `PeriodBoundaryStrata` in the original complex family. The conclusion is intrinsic to each stratum. It does not identify a singular mixed Hodge module across strata, and it does not cover higher-genus curves or reducible fibers.
