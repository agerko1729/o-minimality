# Orienting the cup product in weight one

`SharpPeriods.PureRiemann.verified` applies to compact Hausdorff spaces with a conformal atlas, finitely generated first and second integral homology, and second Betti number one. If a complex subspace of the first Betti space has local holomorphic primitives and half the ambient dimension, it equals the full holomorphic period subspace. The singular cup product evaluated on a suitably signed primitive second integral homology class gives an integral Riemann form. The bilinear form is unique among these choices. If the subspace is nonzero then the oriented class is also unique modulo torsion.

`Orientation` obtains a primitive generator of integral homology modulo torsion in degree two. `Sign` shows that a real quadratic form with no nontrivial zeros has constant sign. The main module combines these two arguments with the two cup relations in `PureDisk` to obtain the Hodge–Riemann conditions. The result implies opposition and polarizability via `PureRotation.Riemann`.

The theorem takes a dimension equality as a hypothesis and does not assert unimodularity of the bilinear form.
