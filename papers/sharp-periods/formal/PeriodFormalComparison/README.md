# Formal Gauss–Manin comparison for smooth pairs

Import `PeriodFormalComparison` for the bundled theorem
`SharpPeriods.FormalComparison.verified`.

A `Probe` maps a finite smooth diagram to an algebraic pair.
The maps on affine rings are natural and annihilate the ideals.
The Čech indices and their incidences match up to relabeling
and signs. The algebraic pair may be singular.

* `Probe.morph` and `Probe.kahler` give horizontal maps from
  the intrinsic completed cohomology in any degree to the smooth
  chart module and the ordinary Kähler module. `kahler_class`
  identifies the actual pullback on cocycles. `compares_connection`
  proves the rule for arbitrary absolute lifts of those cocycles.
* `Probe.compare` gives a horizontal isomorphism onto the
  degree subspace `deRham` when the smooth charts realize the
  same algebraic diagram, allowing a surjective change of
  presentation with the pulled-back ideals. The Jacobian
  calculation in `Affine.smooth` splits the first infinitesimal
  neighborhood, so formal smoothness needs no separate proof.
* `Pair.cover` builds the relative diagram of an embedded smooth
  projective pair. `Pair.origin` proves geometric origin of its
  intrinsic connection. `Pair.presented` and `quotient` allow
  other presentations. `Pair.complementary` applies on the
  complementary opens of projective logarithmic pairs.
* `unrestricted`, `projective` and `complementary` give graph
  definability on semialgebraic cuts. `detected` works for a
  singular pair when the pullback of the specified subsystem
  remains independent in a module of geometric origin.

The comparison for an arbitrary probe need not be injective.
This development does not produce smooth probes detecting the
cohomology of every singular pair.
