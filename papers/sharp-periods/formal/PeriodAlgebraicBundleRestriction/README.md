# Restriction and comparison of regular sections

`SharpPeriods.AlgebraicBundleRestriction.verified` proves `Claims`. Let `f : X ⟶ Y` be any morphism of smooth complex schemes. Let the connection `F` on the vector bundle `M` on `X` satisfy the rational curve test, and let `G` on the vector bundle `N` on `Y` be regular singular. An `ArithmeticPullback.Identifies` gives fiberwise complex linear identifications of the duals carrying horizontal lifts along paths. It has no algebraicity or definability condition.

* `comparison` and `geometric` give the unique matching sheaf isomorphism on the same base, commuting in both directions with the full ring of differential operators.
* `restriction` gives a unique regular section on every open `U` of `X` mapping into the domain of a given regular section on `Y`. The evaluations agree on every dual vector under the specified identification.
* `morphism` gives a unique sheaf morphism from `N` to the direct image of `M` inducing the matching sections.
* `periods` states the section result using ordinary relative homology classes and their evaluations for any compatible geometric realizations.

The proof passes to independent affine frames, applies the full comparison theorem to the pulled-back connections, recovers regular coefficients from global sections on the affine source, and glues by uniqueness on complex points. It allows base maps with non-dense image.
