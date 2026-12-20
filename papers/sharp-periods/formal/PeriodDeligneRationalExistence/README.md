# Rational affine curves from their function field

`SharpPeriods.DeligneRationalExistence.verified` applies to a finite-type complex domain R. It proves that an isomorphism of its fraction field with the one-variable rational function field is equivalent to the existence of a finite birational presentation by a punctured affine line. No normalization, coordinate, pole list or compactification is required as input.

A nonconstant element either is polynomial or has a finite pole. In the latter case the proof translates the pole to zero and reverses the parameter. Reversal of the polynomial equation gives an integral parameter. The remaining punctures are the denominator roots of a finite set of generators. Bézout identities show the inverse of every denominator factor lies in the algebra obtained by adjoining this integral parameter. This proves finiteness and gives the normalization.

For any finite marking, `canonical` gives a unique mixed Tate structure on the original relative degree-one cohomology compatible with all enlarged logarithmic presentations. `marked` covers every nonzero marking ideal, including the unit ideal defining the empty marking. The preceding group proves strict functoriality and polarizability of the grades.
