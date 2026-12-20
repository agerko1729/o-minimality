# Perverse cohomology on a smooth stratum

The main theorem is `SharpPeriods.RelativeBetti.Perverse.verified`. For every finite-type complex scheme pair over a finite-type complex base, `strata` constructs a finite partition of the entire Zariski space. Every piece is a smooth affine immersion of pure relative dimension over the complex numbers. The partition satisfies the frontier condition. A single finite smooth affine hypercover and a single bound on the nonzero Betti degrees work on all pieces.

Over each piece of complex dimension $d$, the rational and complex direct images of the restricted pair belong to the bounded derived category with finite locally constant cohomology. In perverse degree $k+d$ they are the respective flat Betti systems in conventional degree $k$, shifted by $d$. Complexification of the rational perverse cohomology gives the complex perverse cohomology. The same comparison works after any finite-type base change into one piece, using the shift selected for the new base. The shift describes middle perversity on a smooth base of that pure dimension.

## The single-stratum category

A finite local system has at every point a finite-dimensional stalk with linear representatives on a neighborhood whose germs remain a basis. `Frame.sections` and `Frame.restrict` identify its sections on smaller opens with locally constant functions and their restrictions. Exactness at stalks and the five lemma show closure under the cohomological operations in a distinguished triangle. The bounded complexes with this cohomology form a triangulated full subcategory of Mathlib's derived category.

On a single stratum the stratum inclusion is the identity. Thus support and cosupport mean that ordinary cohomology vanishes above or below the degree shifted by the complex dimension. `t` constructs the induced Mathlib t-structure. `Hperv` takes its upper and lower truncations at the specified degree and shifts their slice into the heart. `localFormula` proves the resulting identification as a natural isomorphism of functors.

These theorems compute the direct image **after** restricting the pair. They do not construct a perverse t-structure across a boundary between strata or assert that arbitrary nonproper direct images commute with restriction.
