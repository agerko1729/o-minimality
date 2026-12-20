# Ordinary integrals of logarithmic forms on singular edges

[Smooth](Smooth.lean) identifies the absolutely convergent integral of
`dF/F` over a continuous semialgebraic simplex of dimension one with
the endpoint difference of a continuous logarithm of its values.
The function `F` must be nonvanishing along the edge and have a
continuous differential there. [Affine](Affine.lean) gives the formula
for a coordinate minus a pole.

[Exceptional](Exceptional.lean) proves finiteness of the exceptional
set using almost-everywhere analyticity and cylindrical decomposition.
[Velocity](Velocity.lean) proves integrability from bounds on the
absolute Jacobian minors. The velocity can be unbounded. [Formula](Formula.lean)
uses the fundamental theorem of calculus for a continuous primitive
with derivative off a countable set.

The closed declaration is `SharpPeriods.PathIntegral.verified`.
