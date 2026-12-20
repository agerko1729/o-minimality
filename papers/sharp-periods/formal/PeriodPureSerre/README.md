# Curves finite over the projective line

`SharpPeriods.PureSerre.verified` proves the coherent dimension table and Hodge conclusions from a two-chart presentation by smooth integral algebras. The algebraic input `Raw` consists of bases over the line on each chart which are still bases over the punctured line on the intersection. Its transitions preserve the two base maps `x ↦ t` and `x ↦ 1/t`.

* `Basis` and `Frame` apply Birkhoff–Grothendieck factorization to the two bases.
* `Differentials` uses perfect trace duality to identify the transition weights for forms as `−2−dᵢ` when the weights for functions are `dᵢ`.
* `Constants` proves that the algebra of global functions is a finite-dimensional complex domain and hence the scalars.
* `Dimension` localizes the rank computation on the Kähler module and obtains smoothness of relative dimension one.

The geometric conclusion applies to a smooth separated absolute scheme with these chart rings, quasi-compact scheme and compact space of complex points. It gives polarized integral Hodge structures in every degree, strictness, and the signed cup form in degree one. No choice of a Hodge filtration or duality map is required. The duality assertion computes the dimensions of the coherent rows and their transition frames.
