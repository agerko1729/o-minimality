# Relative cohomology under a finite modification

`SharpPeriods.DeligneExceptional.verified` constructs an effective mixed Hodge structure on each cohomology group of a separated finite-type complex scheme with an arbitrary finite marking. The input `Model` requires a finite scheme map from a smooth scheme satisfying `DeligneTerms.Pure`, bijective on complex points outside a finite exceptional set.

Enlarging the marking to include the exceptional points makes projection an isomorphism on integral relative homology. Pullback transfers the smooth marked filtration to the enlarged pair. In positive degree, forgetting the extra marks is surjective on cohomology, with kernel in weight zero. The degree-zero structure is of type (0,0). The resulting groups and lattices belong to the original pair. Existence of a suitable modification in general is a separate geometric question.
