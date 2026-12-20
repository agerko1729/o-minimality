# Formal and topological contractions

`SharpPeriods.AlgebraicBundleMotion.Contraction K I J` gives the ideal inclusion for a smaller closed locus, and a family of algebra endomorphisms over the base. Each endomorphism preserves both ideals. The family joins the identity to a map into the smaller locus. Every element moves by a finite linear combination with continuously differentiable complex coefficients.

`Contraction.equivalence` proves bijectivity on completed relative cohomology by Cartan homotopy. `Contraction.equiv` gives the homotopy equivalence of complex point spaces. The maps respect the original inclusion.

`Supported K I` allows smooth quotients, radical replacement, unions with supported intersections, and contraction to supported closed subsets. `present` lifts the criterion through any surjective polynomial presentation. `persists` handles a change of coefficient ring. `localize` and `finite` concern localization of cohomology and generic finiteness under their respective finiteness and smoothness hypotheses. `verified` includes absolute Hartshorne comparison over ℂ with the original support. The relative sheaf result is in `PeriodAlgebraicBundleSupportedAtlas`.
