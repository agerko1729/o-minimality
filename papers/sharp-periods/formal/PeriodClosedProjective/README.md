# Gauss–Manin systems for smooth closed subschemes

Use a smooth projective scheme with homogeneous coordinates
generating its graded algebra in degree one. The input is a finite
list of closed immersions into this scheme, smooth over the field,
and an ordered incidence diagram of maps commuting with the
immersions. A pair can use the identity for the ambient member
and the given closed immersion for the marked member. No homogeneous
ideals or independent projective presentations of the members
are required. For the usual projective space,
[`projective_space`](ProjectiveSpace.lean) discharges the
smoothness assumption on the ambient scheme.

The namespace is `SharpPeriods.SmoothProj.Closed`.

* [Pullback](Pullback.lean) presents the inverse image of an affine
  open by a quotient ring. Localization is stable under the resulting
  categorical pullback. [Atlas](Atlas.lean) descends normalized
  coordinates and compatible restrictions to the quotient charts.
* [Choose](Choose.lean) chooses projective coordinates that work
  on all the members at once. [ChartChange](ChartChange.lean)
  identifies the map from each new chart to its original chart.
  [Smooth](Smooth.lean) proves that every intersection on every
  member is standard smooth. `affineCover` covers the original
  member, and `intersections` identifies the intersection opens.
* [Diagram](Diagram.lean) proves that the diagram uses the original
  scheme maps. The connection on its ordinary Čech–de Rham
  cohomology has mixed geometric origin.
* [Equation](Equation.lean) gives the canonical connecting rule.
  On a connected implicit patch, `principal` gives a regular
  equation for any differential subquotient on a nonempty principal
  open. If an equation is already regular across the whole patch,
  `unrestricted` tests it on relative cocycles at the generic
  point. The graph conclusion then holds on arbitrary semialgebraic
  cuts, including ones inside the exceptional locus of another frame.

The construction uses smooth members and compatible embeddings
into a single scheme. Resolving a general singular pair and
comparing the resulting system with a mixed Hodge module are
separate problems.
