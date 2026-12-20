# Étale transport of rational graph filtrations

`SharpPeriods.SpecializationBaseChange.verified` includes `SpecializationRelative.Claims`. For a formally étale map of complex algebras with smooth source, it proves compatibility of the rational graph filtrations with semilinear maps of coherent coefficient modules. If the image generates the target module, the span over the target ring of the image of each step is exactly the corresponding target step. This applies to étale pullback and restriction to open subschemes.

`Fields` proves the chain rule using finite projectivity of Kähler differentials. Every vector field in the source extends across the formally étale map. `Scalar` uses these two facts in opposite directions to show stability and finite generation after change of ring. `Theorem` treats coefficients using the tensor expression for the filtration.

The result takes a uniformly specializable scalar graph over the source. On a chart with an exact coframe this input is automatic. The action on the jet coefficients is semilinear. Commutation with tangential action needs a horizontal comparison of the two connections.
