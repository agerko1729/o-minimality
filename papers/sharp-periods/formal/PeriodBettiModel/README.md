# Models of the same family of pairs

The grouped target is [`SharpPeriods.BettiModel.verified`](Theorem.lean). A homeomorphism in every fiber must preserve the relative subsets, and both directions must be jointly continuous over the base.

[Product.lean](Product.lean) transports local products. [Path.lean](Path.lean) compares the two families pulled back to a whole path. In every degree, the resulting maps commute with actual singular cohomology transport, preserve the integral lattice and identify the germs of the Betti local systems. [Flat.lean](Flat.lean) also gives a test for parallel subspaces in terms of transport.
