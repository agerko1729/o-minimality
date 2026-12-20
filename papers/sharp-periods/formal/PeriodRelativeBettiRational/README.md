# Rational relative derived images

The main theorem is `SharpPeriods.RelativeBetti.Rational.verified`.
For a complex scheme of finite type, a closed subscheme and a morphism to a locally finite type complex base, it compares the actual relative direct images over the rationals and complex numbers. There is no properness, separatedness, smoothness or local triviality assumption.

`image p i` is the right derived direct image of the shifted cone of restriction from the rational constant sheaf to the ordinary direct image of the rational constant sheaf of the closed subspace. `scheme` identifies this object of Mathlib's bounded below derived category with the sheafified complex of relative singular cochains on inverse images of open neighborhoods. `scalarExtension` is the functor on that derived category induced by the exact scalar extension functor on sheaves. `comparison` identifies the extension of the rational object with the complex derived image, and `compareHigher` compares the cohomology sheaves.

A rational-linear retraction of the inclusion of the rationals in the complex numbers transfers the singular resolution and acyclicity results. The comparison itself comes from changing coefficients on individual singular simplices. The proof that this computes scalar extension after sheafification uses finite integral homology on a basis of neighborhoods. In any affine chart of the base, finite generation holds over every semialgebraic subset of the chart. Mayer–Vietoris over a finite affine cover of the inverse image also treats nonseparated spaces.

The statements compare objects over the original base. They do not assert that restriction of a nonproper derived image to an arbitrary fiber computes the cohomology of that fiber.
