# Smooth projective complex curves

`SharpPeriods.PureIntrinsic.verified` takes an integral complex scheme `X` smooth of relative dimension one and projective over ℂ. Here `Projective X` means the existence of a closed immersion over ℂ into some ordinary projective space. The theorem produces properness, compactness of the complex points, and `Conclusion X`.

In `Conclusion`, the `PureHyperHodge.Curve` result includes strictness of the differential in the form filtration on the algebraic Čech complexes, the canonical integral Betti Hodge structures in all degrees and the Betti numbers 1, 2g, 1. The `PurePolar.Realized` result includes the polarization in degree one given by the singular cup product on a signed primitive generator of the top integral homology modulo torsion. It also identifies the top Hodge step with periods of holomorphic local primitives for every compatible algebraic atlas. The genus `g` is obtained in the proof. The hypotheses involve neither a choice of coordinates nor a Hodge theoretic input. `transfer` applies to all isomorphic smooth absolute pairs. `fiber` applies to a smooth geometric pair with empty mark on a fiber isomorphic to `X`.

`Separable` computes the rank of the differentials after tensoring with the fraction fields in an integral extension. The algebraic field extension is separable in characteristic zero, hence formally étale. `Degree` applies Noether normalization and relates relative dimension to this rank on a nonempty standard smooth chart. `Model` obtains a dimension-two graded domain using `PeriodPureEmbedded`. `PeriodPureProjection` then supplies the Hodge structure and polarization.

This statement concerns individual smooth integral curves. It does not construct the variation or a family of generators for top homology.
