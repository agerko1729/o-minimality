# Absolute and relative H¹ of rational affine curves

`SharpPeriods.DeligneRationalCurves.verified` gives filtrations on the ordinary integral Betti cohomology of an affine curve with a rational normalization. The marking is any finite set of complex points, including the empty set. It can omit every singular point. `Chart` specifies a finite injective birational map from the coordinate ring to the ring of a punctured affine line.

The proof constructs a finite auxiliary marking containing the conductor locus. Its relative cohomology maps onto that of the original pair, with kernel contained in weight zero. The quotient is mixed Tate and has polarizable grades. `formula` computes both filtrations as the images of the steps from any such enlargement. `independent` proves that the entire structure is independent of the normalization chart, the auxiliary marking and its enumeration. `natural` treats arbitrary regular maps carrying the specified marks to marks. No dominance assumption is needed.

`singular` gives an absolute example with a nonsplit rational weight extension. It is the singular affine scheme obtained by identifying 1 and 2 in the multiplicative group.
