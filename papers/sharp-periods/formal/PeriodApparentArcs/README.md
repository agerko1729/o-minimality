# Selecting transverse arcs

`SharpPeriods.ApparentArcs.verified` constructs a punctured complex disc in a principal open of a smooth complex affine scheme. The base point can be on its boundary. The curve lies over any given neighborhood of that point and has the prescribed constant velocity in differential coordinates. The directional derivative of an equation vanishing on the excluded locus must be nonzero at the point.

`local_inverse` derives analytic inverse germs for an arbitrary exact coframe by transporting it to an affine chart with a standard smooth presentation. `moving` and `lift_moves` prove the differential equation on every regular function. Finite generation makes the analytic neighborhood common to all functions.

`select` describes the graph of the curve on a sufficiently small punctured disc by polynomial conditions on regular functions. A small ball in affine generator coordinates selects the local inverse sheet. Its lift is unique by localization. The test records the disc parameter in two real coordinates. No estimates on the radius or degrees are made.
