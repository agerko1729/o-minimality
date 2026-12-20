# An affine family with empty marking

`SharpPeriods.Hyperdescent.Single.verified` identifies the single-node diagram
of a tower of algebras ℂ → K → R with singular homology over ℂ of the
scheme-theoretic fibers of Spec R → Spec K. The marked subscheme is
defined by the unit ideal. There is no smoothness or finiteness condition
on the tower.

* `classes` and `linear` compare the two presentations of diagram homology
  with the same relative Betti space. `linear_apply` proves agreement.
* `image` identifies the actual representative coming from any absolute
  cycle in the character fiber. Its map is `actual`.
* `travels` identifies the two endpoint relations for any continuous path
  of base characters. The proof constructs a homeomorphism over the
  entire interval.
* `overClasses`, `overLinear`, `over_image` and `over_travels` give the
  corresponding results after a scheme base change. The endpoint
  morphisms from Spec ℂ to the new base must be closed immersions.
  This holds on bases locally of finite type over ℂ.

The result compares relations on classes. It makes no assertion of
local triviality or of uniqueness of transport across exceptional fibers.
