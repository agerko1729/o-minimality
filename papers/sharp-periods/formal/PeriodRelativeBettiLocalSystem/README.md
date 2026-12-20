# Local systems of relative Betti cohomology

`SharpPeriods.RelativeBetti.LocalSystem.verified` combines the rational derived image, its complex Betti system and the integral cohomology lattice. One algebraic partition works for every degree and every pair in a finite family. The conclusions hold after pullback along any morphism of finite-type schemes whose image lies in one piece. The direct image is taken **after** that base change.

`rational` identifies the cohomology sheaf of the rational shifted cone with the flat complex fields taking rational values on integral cycles. `fiber` identifies its stalk with the rational cohomology of the scheme-theoretic fiber. `representative` evaluates a neighborhood class by ordinary restriction to the fiber. The rational vectors are precisely the rational span of the lattice arising from integral cohomology modulo torsion.

`charts` gives simultaneous local coordinates in all degrees. On each subopen, `trivialize` and `trivializeC` identify the sections with locally constant functions into fixed vector spaces. These identifications commute with restriction. The comparison between the rational and complex coordinates is the coefficient map of the inverse-image pair over the larger neighborhood. On the smaller neighborhood, integrality is membership in one fixed lattice.
