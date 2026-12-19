# Removing an exceptional locus in period continuation

[`Etale.unrestricted`](Unrestricted.lean) extends graph definability
from one nonempty principal open in the coordinates to every
semialgebraic cut of a smooth étale stratum. The equation must be
flat and holomorphic on that stratum. The real incidence of the
stratum must be semialgebraic. The hypothesis on the principal open
includes arbitrary auxiliary parameters and rational pairings.

The exceptional set may contain the entire parameter domain.
The proof uses two triangulations and never requires a single
horizontal vector on the whole domain.

1. An [implicit analytic window](Window.lean) reduces the system to
   a flat equation on an ordinary ball. [Local uniqueness](Unique.lean)
   gives the [covering space](Covering.lean) of germs and
   [homotopy lifting](Homotopy.lean) transports a prescribed value.
2. [Triangulation](Hardt.lean) labels the principal locus. Each
   smaller face lies in the closure of a larger face from that locus.
   Their union has a [contraction](Contract.lean) fixing any specified
   starting point of the smaller face.
3. A [duplicated incidence](Principal.lean) makes the full horizontal
   vector a permitted readout on the larger face. [Relative closure](Extend.lean)
   gives its graph on the smaller face.
4. Triangulate the intersection with the actual cut.
   [Transport uniqueness](Transport.lean) identifies the prescribed
   scalar values on each piece. [Projection](Evaluate.lean) removes
   the chart coordinates.

The more general `Etale.across` only needs a semialgebraic pair
with the indicated relative density. These are definability
results. The proof assigns no quantitative costs to the implicit
windows or to a choice of principal open.
