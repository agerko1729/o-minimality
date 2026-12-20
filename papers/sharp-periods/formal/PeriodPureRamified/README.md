# Ramification and the period around a puncture

`SharpPeriods.PureRamified.verified` proves that an algebraic map between smooth integral projective curves carrying the source complement into the target complement respects the logarithmic Hodge filtration.

For any degree-one Betti class, the period of its pullback around a source puncture lying over a target puncture equals the original period times the local ramification index. At any source puncture mapping to an ordinary point, the pullback period is zero. The index is defined by the order of vanishing of a target coordinate in a source coordinate. The proof gives a positive finite order wherever it is needed.

`Order` changes the local logarithmic primitive by an ordinary holomorphic primitive. `Pullback` first obtains the formula for logarithmic forms and then uses the strict meridian sequence to obtain it for all classes. The algebraic morphism is assumed to be defined on the stated compactifications.
