# Comparing fibers to detect admissibility

`SharpPeriods.SaitoDetection.verified : Claims` considers two accepted graded-polarized variations on regular realizations of two stable pairs over the same smooth base. The ranks, weights, cohomological degrees and shifts can differ. If each ordinary mixed fiber of the first admits a rational injection into the second and the second passes both boundary tests, the first passes both tests. The dual statement holds for rational surjections. The comparison preserves the integer-indexed W and F. It can be chosen separately at every point.

On each punctured disc, take two horizontal frames and a common unipotent cover. Outside a countable subset of the upper half-plane **every** rational map of mixed fibers preserves the filtrations under flat continuation. Analytic minors and countability give this fact. The space of such maps is stable under simultaneous deck transformation. Orthogonal Hodge projectors on the pure grades preserve each mixed subobject. Graded polarization and unipotence force the comparisons to commute with the deck transformation on the cover, hence with both normalized residues. The limit comparison in `PeriodSaitoExact` now applies.

This does not construct a global flat comparison on the base. Both ordinary variations are assumed. The larger one supplies boundary admissibility.
