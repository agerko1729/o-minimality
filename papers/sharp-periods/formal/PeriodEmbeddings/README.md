# Compatible algebraic embeddings of intersections

Import `PeriodEmbeddings`. The namespace is `SharpPeriods.Embeddings`.

* `generators` chooses a finite polynomial presentation of every
  coordinate algebra. `Generators.ambient` enlarges the variables
  at each intersection to include all the generators on its faces.
  `Generators.smooth` proves smoothness of every ambient algebra over
  the base. Face maps are renamings of variables.
* `Generators.closed` proves that the maps to the original algebras
  are surjective with the required inverse images of the ideals.
  `Generators.atlas` gives an atlas of the same topological pair.
* `Hom.induced` is the action on completed cohomology.
  `Hom.natural` proves naturality on ordinary Betti classes for
  morphisms of pairs commuting with the charts.
* `Generators.restriction` identifies the ambient period with the
  period of the restricted class. `Generators.independent` compares
  two choices of generators, even if the loci are singular.
* `verified` collects the existence, lifting and period assertions.

For naturality the map on points preserves tame simplices, by
polynomial substitution and projection. Tangent evaluations agree
almost everywhere on each simplex. The resulting integral identity
descends to the total homology and commutes with augmentation to
ordinary relative homology.

The claim about integration uses no surjectivity or injectivity
of the map from ambient completed forms to forms on a singular
coordinate algebra.
