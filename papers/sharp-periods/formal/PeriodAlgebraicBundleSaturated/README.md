# Base change in finite filtrations

`SharpPeriods.AlgebraicBundleSaturated.verified` proves `Claims`. These are algebraic results about complexes with commuting scalar actions. The hypotheses concern only the individual rows.

- `Data.Test` asserts that the induced map identifies cohomology after scalar extension to the given common ring on both sides. `Data.away` identifies this test for a principal open with the two assertions that every class lifts after clearing a denominator and every class restricting to zero is killed by a power of the denominator.
- `Data.cube` transfers this property through two commutative Mayer–Vietoris squares under flat scalar extension. `Grouped.Agrees.localized` proves the same for a finite ordered filtration. The connecting maps and cone maps are linear over the base.
- `Grouped.finite` transfers generic finiteness through a finite filtration. `Data.basis` supplies independent global classes which span after multiplication by powers of one fixed nonzero base element. This does not require finite generation before localization.
