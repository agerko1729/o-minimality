# Removing components contained in a marking

For an affine algebra and relative ideal `V`, `support V` is the
quotient by the intersection of the minimal primes **not**
containing `V`. Its reduced closed locus is the closure of the
unmarked part. This construction can be made over the generic
base itself without choosing or ordering geometric components.

* `Support` proves that every prime missing `V` lies on this
  locus, that its marking contains no component, and that this
  last property persists under flat base change by going down.
  A surjection with kernel contained in every prime outside the
  marking preserves the rational function field condition there.
* `Theorem` proves these comparisons for the relevant tensor
  products and reductions. `SharpPeriods.BoundarySupport.verified
  : Claims` gives the simultaneous normalization data over a
  geometric generic field after deleting the wholly marked
  components.

`Off` places **no** condition on the function fields of components
contained in the marking. The statement here concerns algebraic
supports. Transfer of the relative cohomology requires excision.
