# Polarized Hodge structures in every genus

[`SharpPeriods.PureHyperHodge.verified`](../PeriodPureHyperHodge.lean)
proves that the canonical Hodge filtration is opposed and integrally
polarizable in every degree on two families of smooth projective complex
curves.

| Equation on the affine chart | Genus | Order used for the rotation |
| --- | --- | --- |
| `y² = x^(2g+2) + 1` | `g ≥ 0` | `2g+2` |
| `y² = x^(2g+1) + x` | `g ≥ 1` | `4g` |

The underlying schemes are the standard projective spectra in
[PeriodPureHyperScheme](../PeriodPureHyperScheme/README.md). The marked part
is empty. The filtration comes from Kähler form degree and the lattice from
integral singular homology. The theorem also applies to any unmarked
geometric fiber isomorphic to one of these models.

* [Scale](Scale.lean) and [Rotation](Rotation.lean) construct the regular maps
  of both polynomial charts and their overlap.
* [Action](Action.lean) computes the induced action on actual Betti cohomology
  by naturality of integration. If the multipliers of `x, y` are `z, a`,
  the eigenvalues on the holomorphic coordinates are `z^(j+1)/a`.
* [Criterion](Criterion.lean) applies the [rotation criterion](../PeriodPureRotation/README.md).
  It also treats degrees 0 and 2 and proves vanishing above degree 2.
* [Examples](Examples.lean) verifies the branch data and places all
  holomorphic eigenvalues strictly in the upper half-plane.

The general result for a reciprocal branch polynomial requires a rotation
with the indicated spectral property. The two displayed families satisfy
that property without any Hodge assumption. The polarization is a choice
of integral form obtained by averaging. No identification with the
cup-product pairing or principal polarization is asserted.
