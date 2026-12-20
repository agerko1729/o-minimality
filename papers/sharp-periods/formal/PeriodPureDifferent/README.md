# Perfect trace duality over an affine line

`SharpPeriods.PureDifferent.verified` identifies the module of algebraic one-forms on a smooth complex domain, finite free over the polynomial or Laurent polynomial ring, with its dual over that ring. The isomorphism is the explicit matrix trace of `PureTrace`. The conclusion holds at ramification points as well.

The general statement accepts any base with a Kähler generator, a coordinate with derivative one, and a principal parameter of derivative one at each character. The extension is a complex domain of finite type with projective Kähler module.

* `Point` represents a functional supported at a character by an element with constant coordinates in the algebra basis. Its multiplication matrix specializes to rank one.
* `Residue` divides products by the base parameter and differentiates the matrix equation. Vanishing against the trace pairing forces the quotient to vanish at the chosen point. A local generator of the point ideal from `PureFiniteLine` gives a contradiction.
* `Parameter` supplies the parameters on the line and the punctured line.

The proof uses `TransverseSpecialization.simple` to detect a proper image in the finite dual module by a simple quotient supported at a complex character.
