# Strict pullback along scheme maps

`SharpPeriods.DeligneNatural.verified : Claims` gives strictness of ordinary relative Betti pullback for both filtrations whenever a morphism of the resolving scheme diagrams lifts the map of pairs. The schemes have to satisfy the individual purity criterion, and compatible finite affine covers must exist for each diagram. The proof constructs synchronized covers for the map itself by intersecting an affine source chart with the preimage of an affine target chart and using separatedness.

`Resolution` packages these geometric data. `Resolution.agrees` proves equality of the mixed structures for two resolutions related by a zigzag of augmented regular maps. These maps may retain all incoming faces while changing the shapes. The comparison does not require the same chart selections, coordinates or maximal simplicial level. Existence of a zigzag between arbitrary resolutions is an additional geometric question.
