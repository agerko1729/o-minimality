# Agreement for a marked projective curve

`SharpPeriods.PureCompactPair.verified` identifies the mixed structures on every relative Betti group of a smooth integral projective complex curve with finitely many marked points.

* `Lifts` pulls the analytic primitive on an algebraic sheet through the coordinate functions of the curve atlas. The actual singular cocycle representing the first relative Čech step then belongs to the logarithmic Hodge step of the identity compactification.
* In degree one the weight-zero term is the kernel of forgetting the marks. The meridian space of the identity compactification is zero. Above the first Hodge step, vanishing follows from the absolute flag and the effective structure on the kernel.
* In degree two, the map forgetting the marks is injective and the second Hodge step vanishes. Degree zero has type (0,0), and higher degrees vanish. Strictness of morphisms of mixed Hodge structures gives equality.

`agrees` compares any compactification to the construction from the finite set of points. `scheme` and `original` identify the mixed structure and its Hodge filtration for a pure closed marking with finite image on complex points.
