# Algebraic pairs on integral affine rational curves

`SharpPeriods.DeligneCurveDegrees.verified` covers every finite-type integral affine complex algebra whose fraction field is the rational function field in one variable. The closed relative part can be any ideal locus, including the empty locus and the whole curve. The ambient curve may be singular.

In degree one, `first` identifies the steps with the images of the logarithmic filtrations of any normalized enlarged pair when the marking is proper. The construction in `DeligneRationalCurves` takes care of the singular fibers of normalization. In degree zero the structure has type (0,0), and all higher cohomology vanishes. `comparison` gives independence from every normalization chart, Tate weights and integral polarizability on the even grades. `natural` gives functoriality for all regular maps respecting the two closed markings on complex points. Strictness follows by `DeligneGeometry.Mixed.Maps.strict`.

The cohomology and integral lattice are those of the relative singular complex of points. This construction concerns individual affine pairs and their maps. It gives no assertion on variations of a family or on higher-genus normalizations.
