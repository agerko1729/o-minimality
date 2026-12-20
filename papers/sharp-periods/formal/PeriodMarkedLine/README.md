# Integral periods of a marked punctured line

Let the finite poles be `a i` and the marks `b 0, …, b m`. All are
distinct. Infinity is also removed. [Paths](Paths.lean) allows any
choices of one positively oriented separating circle per finite pole
and one path from the initial mark to each remaining mark.
[Basis](Basis.lean) proves these classes form a basis of actual
relative singular homology over both ℤ and ℂ, respected by the
coefficient map. [Lattice](Lattice.lean) recovers the precise
integral cohomology lattice by evaluation on that basis.

[Forms](Forms.lean) constructs the relative constants and the
logarithmic classes of the coordinate differences.
[Matrix](Matrix.lean) computes their periods. The diagonal blocks
are the identity and $2\pi i$ times the identity. The remaining
block consists of logarithms of
$(b_j-a_i)/(b_0-a_i)$ determined by the paths. Changing paths
changes each logarithm by an integral multiple of $2\pi i$.
[Normalized](Normalized.lean) gives the dual integral basis.

The closed declaration is `SharpPeriods.MarkedLine.verified`.
