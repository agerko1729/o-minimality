# Intrinsic tests on one boundary fiber

`SharpPeriods.BoundaryInvariance.verified` gives the two boundary tests on a single Deligne extension of any regular realization of the same relative Betti system with the same flags. A suitable local chart always exists, with the power of the cover bounded in terms of the rank. `local_iff` compares an arbitrary such chart with the intrinsic condition `BoundaryMixed.Passes`.

The proof derives a unique constant change of horizontal frame from uniqueness of local sections in the Betti system. It intertwines the deck matrices, their normalized logarithms and the untwisting exponentials. Thus it takes the actual filtrations and their holomorphic limits to the corresponding filtrations in the other presentation. The result does not identify mixed structures having different Betti flags.

Shrinking the disc, passing to a power cover or composing with any nonconstant holomorphic germ fixing zero preserves the two tests. A holomorphic disc through a locally closed immersion that visits the stratum arbitrarily close to the puncture has a unique meromorphic lift after shrinking. The resulting boundary condition `AtGerm` can be tested on any such lift. This includes locally closed strata in compactifications without requiring one particular compactification.
