# Absolute Čech rows in affine coordinates

`SharpPeriods.PureCoordinates.verified` connects computations on a finite diagram of complex vector spaces to the ordinary Kähler rows of an algebraic pair whose marked part is empty.

[Indices](Indices.lean) identifies unmarked indices of the pair with nonempty sets of chart names and matches their signs. [Differential](Differential.lean) proves the actual horizontal differential is the signed sum of pullbacks. [Model](Model.lean) uses a compatible system of linear coordinate isomorphisms to identify the full row and its incidence differential.

[Vanishing](Vanishing.lean) and [Line](Line.lean) give exactness outside the degree of a generator and identify the group in that degree with the complex line. The degree is shifted by the form degree in the total complex.

[Presentation](Presentation.lean) constructs the model from compatible algebra isomorphisms. [Atlas](Atlas.lean) recognizes the isomorphisms on a scheme from the ranges of affine open immersions and their restriction squares. It works for every choice of regions over the given scheme cover.
