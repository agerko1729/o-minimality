# Local motion of distinct points

`SharpPeriods.PureMoving.verified` treats a finite family of continuous, distinct points on a compact Hausdorff surface with a complex atlas. Every path in a sufficiently small neighborhood of its initial parameter admits a continuous family of maps of the surface, initially the identity. The preimage of each initial mark is exactly the corresponding moving point.

`Disk` subtracts the chart displacement multiplied by a continuous cutoff. Near the chosen point it is translation. Near each other mark it is the identity. Compactness gives simultaneous control of preimages over the whole surface. `Labels` composes these corrections one mark at a time. The root file gives the homotopy for each sufficiently short path.

The maps need only be continuous. The result supplies simultaneous maps of the marked pair and its open complement, without asserting that these maps are homeomorphisms.
