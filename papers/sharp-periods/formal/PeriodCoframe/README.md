# The algebraic Gauss–Manin connecting map

Import `PeriodCoframe`. The namespace is `SharpPeriods.Coframe`.
The bundled statement is `verified : Claims`.

## Affine forms

* `relative` constructs differential coordinates from an ordinary
  smooth presentation. `finite` gives coordinates over the complex
  numbers for a finite extension of a rational function field.
  `Coordinates.absolute` combines the two constructions.
* `Coordinates.rule` proves the chain rule for module-valued
  derivations. `Coordinates.basis` identifies the Kähler one-forms
  with coordinate tuples.
* `Coordinates.forms` identifies each algebraic form degree with
  its alternating coefficients. `DeRham.exterior` identifies the
  source with the exterior power of Kähler differentials.
  `Coordinates.derivative` and `Coordinates.pullback` give the
  naturality identities. The inverse uses contraction and division
  by the exterior degree in characteristic zero.

## Diagrams and connections

`Diagram.delta` uses the exterior derivative and signed algebraic
pullbacks. `Model.cohomology` compares its cohomology with the
coordinate complex. `Coordinates.vanishes` bounds the live degrees
in the product used to represent mixed forms.

`Ordinary.kernel` and `Ordinary.unique` prove that the kernel of
projection to relative forms consists of sums of wedges by base
differentials, with unique relative coefficients. For a relative
cocycle lift it to any absolute cochain, differentiate there and
decompose the result. The relative coefficients are closed, and
their classes are the Gauss–Manin derivatives. `Ordinary.existsUnique`
characterizes the flat connection by this rule on *every* lift
and decomposition.

`Connecting.iff_sections` characterizes independent horizontal
families by intrinsic exterior differential reduction identities
modulo coboundaries. `proper`, `smooth_pair` and `projective`
give geometric origin. `unrestricted` yields analytic-language
graphs on arbitrary semialgebraic cuts of a regular algebraic base
when this reduction realizes the specified matrix. No separate
flatness, singularity, or monodromy assumptions enter these results.

These are cohomology computations on finite diagrams of smooth
ambient algebras. Passing from an arbitrary singular family to a
diagram of this kind requires a separate geometric comparison.
