# Regular real zero criterion

[`Criterion.verified`](Theorem.lean) proves both the ordinary and
effective conclusions for an arbitrary collection of lists on open
boxes. A [list](Separate.lean) specifies real analytic entries and
separate rational expressions for all the coordinate derivatives.
Only the degree bound at each level enters the proof. The
dimensions and lengths are controlled by the charged graph arity.

The [hypothesis](Products.lean) counts regular real zeros of square
polynomial systems on independent products. The same list can
occur more than once. Free coordinates can be tested on arbitrary
bounded boxes. The bound on unrestricted free coordinates in the
paper suffices, since any such box is a restriction of the same
system. For the ordinary case an [arbitrary real polynomial](Polynomial.lean)
suffices, with its values rounded up.

* [Clearing a gradient](Jets.lean) preserves regularity. A [compact
  barrier and perturbation](Levels.lean) give component bounds for
  Boolean combinations of sign tests. [Truncation](Truncate.lean)
  only affects free coordinates.
* [Contact rows](Contact.lean) compare the differential of the graph
  equations with rational functions of the ambient coordinates.
  The error is bounded by a local constant times the graph defect.
  [Rank strata](Rank.lean) give walls for the compact sources.
* [Table costs](Charges.lean) keep each graph at degree one and
  format the maximum of its level and arity. [Exponentiation](Shift.lean)
  uses the general scalar extension of paper 4. The extra coordinate
  needed to write the differential equation is absorbed in the
  decomposition bound. The graph itself costs $(2,1)$.
* [Restriction](Reduct.lean) retains every ambient price for a
  set expressible in the smaller language and constructs cells
  there. The expression bound holds in every arity, including
  after alternating quantifiers.
