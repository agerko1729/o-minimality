# The cup product under path transport

`SharpPeriods.PureTravel.verified` proves invariance under the actual singular Betti transport on two stable families. The first family maps to a fixed compact surface with finite distinct moving marks. The second has empty relative part and maps to the surface avoiding those marks. The two resulting pullbacks are required to be surjective. Any function computed by the link cup followed by a fixed evaluation is then invariant.

`Correction` uses a short homotopy on the fixed surface to give maps on both path cylinders. Restriction to the ends computes the two actual Betti transports. Naturality of the cup and homotopy invariance in degree two give invariance over each short path. `Local` compares restrictions of singular transport along subpaths and proves that the value is locally constant along the whole path. The root file supplies short homotopies using the finite moving labels.

The required observations on the two total spaces are continuous. Local coordinates on the base and local trivializations of its entire families are unnecessary in this comparison.
