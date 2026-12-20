# Relative cup product with the complement

`SharpPeriods.PureLink.verified` constructs the pairing from H¹(X,D) × H¹(X∖D) to H²(X) for a finite set D on a complex curve. It also proves a topological naturality theorem for arbitrary pairs carrying representatives of this product.

* `Local` identifies the relative coboundaries as endpoint differences of functions vanishing on D. Repeated subdivision extends locally closed cochains to global singular cocycles with the same local values.
* `Product` uses a relative representative f vanishing near D. The Alexander–Whitney product of f with any representative of the open class is locally closed on X. Changing either representative changes the resulting global cocycle by a coboundary.
* `Pairing` proves bilinearity and agreement with ordinary cup product on classes restricted from X. A commuting square of a map of pairs and a map of their open complements pulls back the product.
* `curve` verifies the support condition on a curve by subtracting the normalized local primitive of f in disks about the marks. This operation preserves integer values.

The construction takes values in the actual second Betti group. It does not select a generator or choose an identification with the scalar field.
