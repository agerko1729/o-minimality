# Intrinsic comparison and pullback on smooth strata

`SharpPeriods.AlgebraicBundleActualPull.Pulls` gives the unique isomorphism from the scheme-module pullback of a completed relative sheaf to another completed relative sheaf. It is characterized by the integration pairing with actual cycles and the covariant derivative chain rule in algebraic coordinates. `inverse` applies to any two smooth homologically stable families with compatible Betti transport for which intrinsic comparison computes the entire bundle.

`Universal` includes the intrinsic derived realization and this pullback isomorphism for *every* further base change from a smooth finite type complex scheme. The morphism itself need not be smooth. For the original family the theorem assumes the local supported atlas condition and the stronger topological criterion `RelativeBetti.Geometric.Supports` on the whole base.

`verified` also constructs one finite frontier partition for every degree under the atlas condition. The universal result starts on each **restricted family**. The initial passage from an unstable original base to a stratum is outside this pullback isomorphism. For affine pairs the algebraic support condition is required on the coordinate ring and the quotient by the marking ideal.
