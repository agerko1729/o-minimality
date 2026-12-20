# The formal derivative as an absolute de Rham witness

`SharpPeriods.AlgebraicBundleWitness.verified` proves `Claims`.
Over a smooth base with differential coordinates, any relative
completed Čech class computed on a polynomial presentation of
the intersection rings gives a class of the ordinary Kähler
diagram. Its image and the images of its formal Gauss–Manin
derivatives admit a **single** absolute witness. The exterior
differential of an absolute lift equals the sum of the coordinate
differentials wedged with lifts of those derivatives, with the
Čech column signs.

* `Form.insert` computes the kernel of reduction to relative forms
  after adic completion by exactness for finite modules.
* `Absolute.formal` contracts the resulting expression and uses
  the formal connecting theorem. `Absolute.along` restricts it
  along a morphism of ambient diagrams.
* `intrinsic` applies this to the projection onto the intersection
  rings themselves. These rings can be singular. On submersive
  diagrams `derivative` recovers the Kähler Gauss–Manin operator.

The witness uses only ordinary absolute forms after restriction.
This permits transport of the differential equation to smooth
hypercover terms even when the family is singular.
