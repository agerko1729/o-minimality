# Generic freeness for differential modules

`SharpPeriods.SpecializationFree.verified : Claims` isolates
the algebraic argument for finite rank without an order filtration.
Let A be a domain and N a module generated under finitely many
additive operators satisfying the product rule. If independent
families over A have bounded size, then N is free of finite rank
after a single principal localization at a nonzero element.

`generic_basis` takes a maximal independent family and clears
denominators simultaneously on the generators and the derivatives
of the family. The saturation of its span under powers of the
common denominator is stable under the operators. Differential
generation makes the saturation all of N. `BasisOn.localized`
transfers the basis to any module realizing this tensor base change.
`generic_rank` gives the rank hypothesis from a finite module over
the fraction field. No bound on the denominator is asserted.
