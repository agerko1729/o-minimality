# Coherent modules with algebraic connection

The closed entry point is `SharpPeriods.AlgebraicBundleFree.verified : SharpPeriods.AlgebraicBundleFree.Claims`. On a smooth complex scheme, a sheaf of modules of finite presentation with a flat algebraic connection is locally free. The same holds for an action of the sheaf of finite-order differential operators. The criterion uses the original scheme, sheaf and operators throughout.

## From the Leibniz rule to free stalks

- `Relations` chooses minimal generators of a finite module over a Noetherian local ring. Every coefficient of every relation lies in the maximal ideal. Differentiability of the relations then puts all their coefficients in every power of that ideal. The Euler field for local parameters acts on the initial forms of degree k by multiplication by k. Krull intersection gives linear independence.
- `Stalks` realizes any finite relation of germs as a relation of sections on a smaller affine open. Étale coordinates centered at a complex point generate the maximal ideal of its local ring. The prolonged vector fields are induced from fields on every smaller affine. The Leibniz identity alone gives the required differentiability.

## From stalks to the sheaf

- `Generators` proves local surjectivity for an epimorphism of sheaves of modules on the open site. A finite local generating family generates the module of germs. Every scheme point on a smooth complex base specializes to a complex point inside an affine neighborhood.
- `Matrix` computes entries, products, restrictions and descents through the cokernel in a local presentation.
- `Spread` lifts a basis of a free stalk to a neighborhood. The equations express a left inverse on the new basis, vanishing on the old relations and a right inverse on the old generators. They hold on a common open since there are finitely many. This neighborhood result applies to an arbitrary scheme. On a smooth complex scheme the complex-point neighborhoods cover by specialization.

`coherent` supplies the Mathlib local-freeness instance. `results` yields the entire `AlgebraicBundle.Conclusions` package with finite presentation as the algebraic finiteness hypothesis. In particular, the graph theorem retains its assumptions on regularity and monodromy or on arithmetic origin. Freeness alone does not imply those properties.
