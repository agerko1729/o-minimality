# The simplicial description of weights on Betti cohomology

`SharpPeriods.DeligneOrthogonal.verified : Claims` expresses the weight step Wₙ in degree k as the annihilator of all total cycles supported in simplicial levels strictly less than k−n. The test evaluates the functional on the corresponding ordinary relative homology classes. This formula applies to the weight construction on resolving diagrams with pure terms.

The underlying duality result only requires the cohomological resolution and cancellation in the diagram. It proves both implications by extending a functional on cycles through projection onto the retained nodes. `above`, `below` and `negative` bound the possible weights without requiring finite dimension of the individual chain spaces.
