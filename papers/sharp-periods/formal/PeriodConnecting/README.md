# Computing the intrinsic connection on absolute forms

Import `PeriodConnecting`. The statements are in
`SharpPeriods.FormalConnection` and the combined theorem
is `SharpPeriods.Connecting.verified`.

* `base_change` proves horizontality for morphisms over
  arbitrary base maps and related vector fields. Classes
  coming from absolute cohomology are horizontal.
* `connecting` and `every_lift` compute the connection
  by lifting the representative to the absolute de Rham
  complex, differentiating there and contracting with
  the base field. The result is independent of both lifts.
* `adjusted` prescribes the actual cochain representatives
  of the derivatives simultaneously for a list of vector
  fields dual to base coordinates.
* `intrinsic_system` supplies absolute cochains for a
  finite linear system of intrinsic classes. Projecting
  gives representatives of the specified classes.
  Contracting each absolute coboundary gives exactly the
  prescribed linear combination of these representatives.

## Construction

Regard the same coordinate algebras over the ground
field and project absolute forms to relative forms.
Projection is surjective at the completion ideal,
also on cochains of each total degree. Restriction
of scalars makes a lift of a vector field into an
absolute vector field. Its absolute action is
homotopic to zero by Cartan's identity. Projecting
this homotopy gives the connecting formula.

Adding the differential of a base function wedged
with a lower-degree absolute cochain does not change
the relative projection. Contraction of this term
projects to the derivative of the base function
times the original relative cochain. This permits
adjusting all the cochain identities simultaneously.
No choice of a basis of cohomology is needed.
