# Algebraic realizations on a full affine chart

[`verified`](Theorem.lean) supplies a globally nilpotent flat bundle and a comparison with parallel transport around **every** point of a smooth stratum of relative Betti cohomology.

[Chart](Chart.lean) starts on a principal open supporting a smooth affine diagram. [Extend](Extend.lean) constructs a differential lattice across the complement where the Betti system is locally constant. Sheafifying the lattice and continuing the local comparison recover the full chart.

[Integral](Integral.lean) handles reducible smooth bases. Derivations preserve minimal primes in reduced rings. The resulting differential module on a component is projective, which gives an integral open chart through each point, including nonclosed ones.
