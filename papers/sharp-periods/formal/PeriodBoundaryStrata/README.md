# Simultaneous smooth strata for rational affine curve families

The closed certificate is `SharpPeriods.BoundaryStrata.verified : SharpPeriods.BoundaryStrata.Claims`.

`stratify` partitions the spectrum of a finite-type complex algebra into finitely many smooth affine locally closed strata with the frontier condition. On each stratum `Works` gives the full conclusion of `BoundaryAffine.Ready` for the absolute curve family and each of the specified relative markings. In particular the systems in degree one have rational graded-polarizable admissible flags that agree with the intrinsic fiber construction. The family may be singular and nonreduced. The input `Tests` requires integral rational reduction and proper markings after passage to each algebraically closed generic field of an integral finite-type test base.

`many` permits finitely many such affine families and a common finite-type complex scheme mapping to their bases. The same construction applies on any closed subset, simultaneously with other selectable conditions on the strata.

* `BaseChange` extends the specialization of rational parametrizations to integral test bases. Their maps need not be dominant.
* `Generic` spreads the finite algebraic data and descends the resulting flags and both disc conditions under a finite étale cover. All markings work on one principal open and every smaller principal open.
* `Theorem` applies the simultaneous generic construction on each integral site. Noetherian induction yields the frontier partition.

The degree-one flags are constructed stratum by stratum. The theorem does not give a variation across jumps of the Betti groups or a canonical mixed Hodge module on the ambient base.
