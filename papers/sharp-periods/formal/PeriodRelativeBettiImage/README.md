# The relative derived direct image

`SharpPeriods.RelativeBetti.Image.verified` proves the bundled statement
`Claims`. The construction uses Mathlib's bounded below derived category of
sheaves of complex vector spaces on the complex points.

Take a morphism of complex schemes `p : X ⟶ S` and a closed immersion
`f : Y ⟶ X`. Assume that X has finite type and S is locally of finite
type. The constant sheaves are Mathlib's sheafifications of constant
presheaves. The restriction morphism sends each constant to the same
constant on the inverse image. With the standard shift convention,

```
Image.image p f = R p_* Cone(ℂ_X → f_* ℂ_Y)[-1].
```

`scheme` gives an isomorphism to the complex of sheafified relative
singular cochains on the inverse images of opens of S.
`schemeCohomology` takes its cohomology sheaves. These statements
allow nonproper maps and singular, nonreduced and nonseparated schemes.
They need no local product assumption. Compactness of the scheme X in
the formal statement refers to its Zariski topology.

## Construction

* `basis_scheme` gives a contraction basis adapted to the closed
  subspace by simultaneous semialgebraic triangulation on affine charts.
  The mapping on cohomology induced by each contraction equals the
  identity. The remaining constant cochains are exact in positive
  degrees, and in degree zero they give the kernel of restriction.
* `resolution_quasi` identifies the resulting augmentation as a
  quasi-isomorphism. `restrict_epi` proves local lifting from the
  closed subspace.
* `regular_onto` lifts sections over a regular Lindelöf open to
  actual cochains. It chooses the first shrunk patch containing each
  simplex. Near any point only finitely many earlier patches matter.
  `covered_flasque` extends sections one chart at a time.
* `local_primitive` proves acyclicity of locally zero cochains using
  subdivision and its chain homotopy. `PairMap.Descent.union` passes
  the cochain comparison from affine opens to their unions. This
  avoids assuming the entire analytic space is Hausdorff or that all
  sections there lift to individual cochains.
* `direct_quasi` compares the pushed singular resolution with the
  neighborhood complex. `derived` applies the flasque computation of
  the shifted cone in `PeriodDerivedImage`.

## Fiberwise comparison

`localSystem` also assumes local products of the topological pair.
The resulting sheaf is the rule of flat classes on the actual fibers.
Over a smooth base `fromImage` uses an isomorphism
`AnalyticDR.Realizes D (cohomology p f k) d` for a locally free
finite type algebraic connection. `agrees_on_sections`, `evaluation`
and `transport` identify its action on sections and its dual on
cycles, including the endpoint images in relative homology over a path.
The integral lattice and finite generation follow from
`PeriodRelativeBetti`.

This comparison does not construct a mixed Hodge module direct image or
a Riemann–Hilbert isomorphism for it. For a subfamily over a stratum,
the derived image here is computed after restricting the family. No
commutation of arbitrary nonproper direct images with restriction to a
closed stratum is asserted.
