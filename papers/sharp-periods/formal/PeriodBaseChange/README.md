# Formal de Rham classes under change of base

`SharpPeriods.RelativeBase.verified` packages the semilinear
action and its compatibility with relative singular integration.

A `Lift` is a commutative square of ring maps. On algebraic
forms, `Lift.pull` sends the coefficient and all the entries of
each differential word through the upper map. The image of
every old constant is a new constant. The map commutes with
the exterior derivative. If the upper map preserves the
indicated ideals, it preserves their powers, so `Lift.forward`
acts on the full adic completions.

An `Arrow` consists of compatible such squares on two
diagrams with the same intersection labels. Its total map
commutes with the vertical exterior derivative and the signed
horizontal Čech boundary separately. `Arrow.induced` is the
semilinear map on cohomology for these presentations.

`Arrow.change` is the induced map on the intrinsic classes
from `PeriodHomotopy`, using polynomial embeddings on
both sides. To compare lifts, first restrict the target
scalars to the old base. The homotopy over that base
identifies lifts agreeing on the closed subscheme. Passing to
the new constants preserves this equality. The resulting map
is independent of the choices of lifts and compatible with
the canonical isomorphisms between embeddings. It respects
identity, composition and equality modulo the ideals.

`Arrow.change_pairs` identifies evaluation after algebraic
pullback with evaluation on the pushforward of the ordinary
relative Betti class. This uses equality of densities on
test germs, integration on continuous tame simplices and
naturality of the Čech augmentation. Algebraic base change
here means a functorial pullback and the compatibility of
period values. No assertion of a cohomology base-change
isomorphism for arbitrary morphisms or singular fibers is needed.
