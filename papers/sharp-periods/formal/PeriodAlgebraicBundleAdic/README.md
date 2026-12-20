# Relative completion along closed unions

`SharpPeriods.AlgebraicBundleAdic.verified` proves generic finiteness of completed relative de Rham cohomology in a finite polynomial ambient space, compatibility with principal localization, and stability of the closed support condition under arbitrary base change.

The support must satisfy `AlgebraicBundleUnion.Pieces` over the base. This includes a finite closed union with smooth reduced intersections relative to the base. Generic finiteness is in the sense of saturation by a nonzero function on a smooth integral base with a coframe. In the localization statement both bases are Noetherian.

`identify` compares the polynomial quotient after change of coefficients with the algebraic tensor product. `loc_leaf` reduces a smooth support to Kähler forms. `combine` compares the Mayer–Vietoris diagrams on both bases. Equality of radicals is enough for the closed union. The localization assertion concerns cohomology and does not require localization and completion to commute on cochains.
