# Total singular chains

Work in `SharpPeriods.Hyperdescent`. This group supplies the homological algebra for [Čech descent](../PeriodRelativeBettiNerve/README.md). Its vertical chains are finite complex linear combinations of ordinary continuous singular simplices. A horizontal differential is an alternating sum of face maps. A homogeneous total chain in degree `k` can use only the columns through `k`.

`QuasiAt` requires surjectivity on cycles up to boundaries and reflection of boundaries in the indicated degree. In [Augment.lean](Augment.lean), `acyclic_iff` identifies the quasi-isomorphism property of the augmentation with exactness of the augmented total complex. [Comparison.lean](Comparison.lean) lifts the cycle and boundary equations downwards through the columns. [Double.lean](Double.lean) uses the two orders of totalization to compare resolutions in two simplicial directions.
