# Geometric origin on any affine cover of a projective pair

Import `PeriodGenericCover`. The namespace is
`SharpPeriods.GenericCover`.

[`verified`](../PeriodGenericCover.lean) proves the closed
proposition `Claims`. Start with the function field of an
implicit semialgebraic complex patch. Embed the two members
of a closed pair in a smooth projective scheme over that
field, presented by a graded algebra generated in degree one.
Use any finite affine cover of the first member and the induced
cover of the marking. The input may present the coordinate
rings of the intersections by quotients of finite-type algebras.

## Hypotheses in degree $k$

The [support test](Degree.lean) in degree $j$ has two alternatives.

1. Give a finite nonempty list of closed pieces covering the
   support. Every intersection of one to $j+1$ pieces is the
   image of some smooth closed subscheme. An empty image is
   allowed. The scheme structures need not coincide.
2. The support is a finite union of members of an
   [arrangement](Arrangement.lean). Its members are images
   of smooth closed subschemes. Each pairwise intersection
   is a finite union of members of the arrangement. The
   intersection can itself be singular.

Apply the test to the first member in degree $k$ and, only
if $k>0$, to the marking in degree $k-1$. The two tests are
independent. There are no cross-intersection or transversality
conditions. [In degree zero](LowDegree.lean) any marking is allowed. For instance,
in degree one a smooth projective first member can be marked by
**any finite union of smooth closed supports**, even with singular
intersections. Both members may have extra nilpotent structure.

[`isolated_intersections`](Points.lean) gives an all-degree
criterion using only pairwise intersections. For distinct smooth
supports, it suffices that each intersection be finite with
smooth singleton representatives. For rational points over the
ground field, [`rational`](Points.lean) constructs the
representatives. The criterion allows empty intersections.

## Conclusions

* The intrinsic completed relative de Rham connection has
  [geometric origin](../PeriodMixed/README.md). It has finite
  rank. In a basis it gives a flat rational differential
  equation with no poles on a nonempty principal open.
* Suppose independent classes span a differential submodule
  with a pole-free equation on the whole patch. Its
  single-valued horizontal pairings are definable on
  every allowed semialgebraic cut there.
  The cut may be contained in the exceptional locus of the
  auxiliary basis.
* The theorem does not assume an arithmetic certificate, a
  smooth structure on the original closed subschemes, or
  standard smooth coordinates on the input cover. It does not
  prove that every singular algebraic pair passes the tests
  or that every section of an abstract Gauss–Manin bundle has
  a representative in this complex. Identifying specialized
  Betti evaluations with horizontal solutions also requires
  a comparison, as in the [smooth-base result](../PeriodCovariant/README.md).

## Changing covers

[`intrinsic`](Intrinsic.lean) extends the chart opens from the
first member to the ambient scheme and constructs the rings,
immersions and restrictions of the intersection diagram.
[`independent`](RelativeOpens.lean) proves that two arbitrary
finite affine covers give horizontally isomorphic intrinsic
modules. The ground field may be a function field. The proof
works for separated members and a locally finite-type ambient
scheme. [`comparison`](Independence.lean) alternatively uses
ambient affine opens and an affine diagonal.

Principal-open inverses on the combined cover give affine
descent to each retained subcover. Naturality for the intrinsic
connection makes these equivalences horizontal. In particular
each smooth representative can be checked in its own adapted
projective charts. The [geometric construction](Theorem.lean)
transports the result to the given cover.

The [diagonal pair](Diagonal.lean) has zero intrinsic cohomology
in every degree, by comparison with an acyclic repeated diagram.
This explains why only the preceding degree of the marking is
needed. The proof uses the
[Mayer–Vietoris argument for closed supports](../PeriodReducible/README.md).
