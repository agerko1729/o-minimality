# Relative class and period on a simultaneous hypercover

`SharpPeriods.DiagramStack.verified` compares the period of any relative algebraic class in a finite diagram with that of its pullback to a diagram of smooth affine schemes. The absolute coordinate algebras are of finite type over the complex numbers. The initial diagram can have singular terms.

* `DiagramCover.resolve` supplies compatible truncated covers in every finite degree. The stack combines the old arrows with signed simplicial faces.
* `Layout.augmented` proves a weighted identity for every test function on the augmented algebra maps. `Layout.cohomology` uses it to lift the original class to the bottom simplicial row, preserving the total differential and degree.
* `agrees` is equality of both pairings on **all** fibers in degree `k` whenever the truncation reaches `k+2`. It uses ordinary singular cohomology, tame representatives, and algebraic pullback on every simplex.
* [The homology and transport comparison](../PeriodRelativeBettiStack/README.md) holds over each piece of one finite algebraic partition. Over an integral base, `origin` extracts a nonempty principal open and the comparison used in the extension of sections.

The pairing does not depend on which tame representative is chosen. The generic transport statement places no smoothness requirement on the original family.
