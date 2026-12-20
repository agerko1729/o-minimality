# Shrinking the base to obtain relative smoothness

[Theorem.lean](Theorem.lean) exports `SharpPeriods.GenericSmooth.verified`.
Let A be a finite-type complex domain and B a complex algebra smooth
over ℂ with a compatible A-algebra structure. There exists a nonzero
element a of A such that B localized at the image of any multiple of a
is smooth over A. There is no dominance hypothesis.

[Cotangent.lean](Cotangent.lean) uses both parts of the Jacobi–Zariski
sequence. A split injection on differentials gives projectivity of the
relative differentials and vanishing of first cotangent homology.
[Local.lean](Local.lean) tests splitting over the residue field.
[Generic.lean](Generic.lean) applies this to every prime above the
generic point using characteristic zero. The complement of the smooth
locus is closed and misses that fiber. The disjoint prime ideal lemma
gives a single denominator.
