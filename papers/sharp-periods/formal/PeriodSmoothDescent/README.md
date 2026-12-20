`SharpPeriods.SmoothDescent.verified` reduces complex smooth affine comparison to a natural comparison on individual coordinate sheets. Its first conclusion produces a finite principal cover of every smooth affine algebra over a field. Each cover generator, and every multiple of it, gives a localization admitting a sheet.

- `Forms` defines the total Kähler complex, functorial pullback, and an isomorphism with the alternating complex of a coframe.
- `Sheets` constructs the principal cover from standard smooth local presentations.
- `Mayer` proves the algebraic Mayer–Vietoris theorem on principal opens by localization of forms and exactness.
- `Affine` combines the algebraic and topological Mayer–Vietoris squares. The elements for which comparison holds on all smaller principal opens form an ideal. This ideal contains the generators of the cover.
- `Points` identifies complex points of the localized algebras with the corresponding principal opens, including their tame cochains.
- `Theorem` allows any affine presentations of the localizations. A `Calculation` gives a natural map from algebraic forms to tame cochains. `Calculation.smooth` proves it induces a cohomology isomorphism on every smooth affine algebra once it does on sheets. The construction and verification of a particular integration map are separate inputs.
