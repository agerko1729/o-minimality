# Transfer through an integral equivalence

The file `PeriodBoundaryAgreement/Theorem.lean` compares two affine presentations over the same smooth base. A continuous family of maps of the relative pairs must induce isomorphisms on integral homology in degree one, and its restriction on every reduced complex fiber must come from an algebraic map. Each fiber must carry the intrinsic mixed structure of `PeriodBoundaryRelative`.

`reads` proves exact equality on both filtrations for the comparison of the Betti spaces. It uses strictness of the resulting morphism of rational mixed Hodge structures. `result` transfers a graded-polarizable system realizing the intrinsic filtrations, with both admissibility tests, in either direction. It needs no algebraic inverse for the map of fibers.

`SharpPeriods.BoundaryAgreement.verified : SharpPeriods.BoundaryAgreement.Claims` certifies the equivalence.
