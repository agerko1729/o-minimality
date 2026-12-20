# Ordinary locus of a holonomic differential module

`SharpPeriods.SpecializationHolonomic.verified : Claims` proves
that a differential module on an integral smooth affine complex
chart with an exact coframe becomes finite free on a nonempty
principal open if it has a good filtration with characteristic
variety of dimension at most the chart dimension. See
[Saito, *A young person's guide to mixed Hodge modules*, §B.1](https://arxiv.org/pdf/1605.00435)
for the filtered differential-module setting.

* `Good` records coherent exhaustive increasing filtration steps,
  the action of commuting coordinate derivatives, and generation
  of the filtration from one step.
* `Good.ideal` tests annihilation of the associated graded module
  degree by degree. Its definition uses the actual ordered
  derivatives on representatives of every filtration step.
* `Good.power` extracts a unary relation for each derivative from
  [the dimension estimate](../PeriodSpecializationDimension/README.md).
  The product of leading coefficients lowers order past the sum of
  the orders of these relations. Descent reduces every section to
  one coherent step after localization.
* `free_on` and `localized` give a basis for every differential
  module realizing the indicated algebraic pullback.

This result proves generic ordinariness. Regular singularity also
requires specialization of the category along curves and at the
boundary, as in [the categorical theorem](../PeriodSpecializationCategory/README.md).
