# Unique continuation of a cycle comparison

`SharpPeriods.ApparentLink.verified` extends a partial identification of the cycle system with a flat bundle along a continuous dense map having the local path-lifting property of `ConnectedLift`. The partial identification must take every local flat cycle section to a horizontal section along paths in the source. The conclusion gives a unique `Link` agreeing with the partial identification at every point of the source.

The proof chooses a Betti basis and a local solution basis near a given point. A comparison at one nearby point determines a constant linear identification of these bases. Nearby source points can be joined above the neighborhood, so parallel transport shows agreement there. Two choices agree even at missing points by injectivity of parallel transport and density.

`principal` uses the complex points of a dense principal open. It starts with a cycle comparison there and an identification of two algebraic connections above that open. The target connection must already exist on the entire affine base. This theorem extends the comparison, independently of how the connection was constructed.
