# The intrinsic relative Betti system on algebraic strata

`SharpPeriods.RelativeBetti.Local.verified : Claims` combines an unconditional algebraic stratification theorem with a comparison theorem for a connection realizing the resulting sheaf.

## Unconditional conclusions

For any finite list of morphisms of finite-type complex schemes with closed relative subschemes, `simultaneous` constructs a common partition of the base into smooth affine immersed strata, with the frontier condition. Every finite-type base change with image inside a single stratum satisfies `Conclusion`, in every degree. In particular this holds on the stratum itself. Separatedness, properness and smoothness of the input pairs are unnecessary.

* The inclusion of each fiber over a basis of analytic neighborhoods and into pullbacks along paths induces isomorphisms on actual integral relative singular homology.
* The cohomology of the derived direct image of the shifted cone of the restriction of constant sheaves is the sheaf of flat relative Betti classes. Restriction to a fiber induces the stalk identification. The construction uses the pair obtained **after base change**.
* The flat lattice is exactly the image of integral singular cohomology. Its kernel under the coefficient map is torsion, as proved in [PeriodRelativeBetti](../PeriodRelativeBetti/README.md).
* Parallel transport of homology classes is equivalent to equality of their images in the homology of the path pullback. Each initial class has a unique lift.

The proof combines [algebraic stratification](../PeriodRelativeBettiGeometric/README.md), [integral descent](../PeriodRelativeBettiDescent/README.md), and [the singular cochain model of the derived image](../PeriodRelativeBettiImage/README.md). The condition `Stable` accepts either topological local products or the weaker homological input `Invariant`. The stratification theorem proves `Invariant`. Both criteria use the same flat sections, sheaf, lattice and evaluations.

## Comparison

On a smooth base, for a supplied `AnalyticDR.Realizes` isomorphism between the analytic de Rham complex of a finite-rank connection and the corresponding shifted cohomology sheaf, `fromImage` identifies the actual relative classes with horizontal sections. `dual`, `evaluation`, `agrees_on_sections` and `transport` identify the duality pairing and flat motion of actual homology classes. The algebraic connection and its realization are inputs to this comparison. No such inputs are needed for the Betti stratification itself.

Special fibers of a nonproper map need not compute stalks of the unrestricted direct image on the ambient base. The assertions here concern the direct image of the restricted family.
