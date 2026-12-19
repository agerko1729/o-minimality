# The flat connection on formal relative de Rham classes

Import `PeriodFormalConnection`. The namespace is
`SharpPeriods.FormalConnection`.

* `gauss` constructs a flat connection on the intrinsic
  cohomology of any finite diagram of finite-type algebras
  over a complex base algebra. Its arguments are complex
  derivations of the base. It is linear in the vector field,
  additive on classes, and satisfies the Leibniz and Lie
  bracket identities.
* `natural` and `horizontal` give compatibility with
  morphisms and arbitrary refinements of diagrams.
* `Vector.identifies` compares with the Lie derivative of
  compatible vector fields on any smooth ambient presentation.
* `scheme`, `independent` and `verified` construct the
  corresponding connection for a scheme pair. The comparison
  of unrelated affine covers is horizontal.

## Construction

Keep the ambient polynomial variables fixed and differentiate
the base coefficients. The lifted derivations commute with
renaming variables. Their Lie derivatives act on genuine
Kähler forms by differentiating the coefficient and acting
on each entry of the differential word. A first-order jet
module with a twisted scalar action proves that these
operations respect the relations of the exterior algebra.

A Lie derivative loses at most one order in any chosen ideal.
It therefore extends to the adic completion. No tangency
to the possibly singular family is required. The derivative
commutes with both differentials of the total Čech complex.
The Lie bracket identity already holds on polynomial
ambient cochains.

Under an algebra homomorphism the difference of two lifts
of the same base field defines a relative tangent vector
along the homomorphism. Contracting along this vector gives
an explicit chain homotopy for the difference of the two
cochain actions. This gives independence of lifts and
horizontality on cohomology even when the chosen vector
fields do not commute with the morphism.

The construction does not require the cohomology groups
to be finite modules. Comparing these algebraic groups
and their connection to a full topological local system
is a separate assertion.
