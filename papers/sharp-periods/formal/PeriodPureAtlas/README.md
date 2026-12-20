# Recovering the Čech rings from an affine scheme presentation

The entry point is `SharpPeriods.PureAtlas.verified` in [PeriodPureAtlas.lean](../PeriodPureAtlas.lean).

For a scheme with two affine opens and a specified overlap, `Two` describes the open immersions, their ranges on scheme points and the two restrictions. `Two.charts` identifies the rings of **any** region presentation on this cover with the affine chart algebras when the marked subscheme is empty. The proof uses the universal property of the scheme regions and the open immersions. The resulting ring isomorphisms make both restriction squares commute. `Two.ofIso` transports the presentation along an isomorphism of schemes.

For the polynomial charts joined on the Laurent ring by the reciprocal coordinate, the form filtration on actual Betti cohomology is of Tate type. Strictness, integral polarizability and opposition follow. The same conclusion holds at a geometric fiber if this two-open presentation is available there. `mark X` gives the closed empty subscheme, so that absolute cohomology uses the same relative singular complex as the other comparison results.
