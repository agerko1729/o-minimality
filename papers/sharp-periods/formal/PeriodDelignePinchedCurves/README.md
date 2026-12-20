# Singular rational curves obtained by identifying marked points

Take a punctured affine line and a nonempty list of distinct marks. Assign an arbitrary label to each mark. The coordinate ring consists of the regular functions agreeing at marks with the same label. The subscheme of the images of the marks is defined by the common kernel of their evaluations.

`SharpPeriods.DelignePinchedCurves.verified` proves finite type, identifies which marks coincide, and supplies the canonical mixed Tate structure on the ordinary relative degree-one cohomology. The rational normalization and comparison follow from interpolation and the conductor calculation. Each identification of two different marks obstructs formal smoothness. The obstruction lifts a tangent vector from one branch using projectivity of differentials and derives a contradiction by differentiating a cubic relation on the other branch.

`glued` pinches 1 and 2 on the multiplicative group. This singular scheme has a nonsplit mixed structure on its degree-one cohomology relative to the image of the marks. The nonsplitting concerns the rational lattice of the original pair.
