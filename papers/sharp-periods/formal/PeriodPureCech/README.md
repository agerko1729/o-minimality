# The intrinsic filtration on scheme periods

The declaration `SharpPeriods.PureCech.verified` in [PeriodPureCech.lean](../PeriodPureCech.lean) ties the ordinary relative Kähler filtration to the actual completed Čech classes and the scheme period pairing.

* `Ordinary` and `Relative` use the zero-ideal comparison of [PeriodAlgebraicBundleOrdinary](../PeriodAlgebraicBundleOrdinary.lean). The two models agree on form truncation, filtered classes and differential strictness.
* `Covers` proves that the comparison for Hartshorne classes commutes with restriction to the intersection rings. Pulling the ordinary filtration back to these classes gives `intrinsic`. Membership in this submodule is preserved and reflected by all changes of affine cover.
* `Period` and `Invariance` describe the images on the dual of true singular homology. For a smooth pair they consist precisely of the integrals of intrinsic filtered classes. They are independent of every coordinate presentation and every cover admitting an affine union cover.
* `Point` and `Integration` prove that over Spec ℂ the actual integration map is a linear isomorphism. Its Betti filtration is bounded and a class belongs to a step precisely when its integral belongs to the corresponding step.

For a general base the Betti image here is obtained from the relative classes of the family. The assertion of perfect integration over a point applies to ordinary forms on the fiber itself. This construction does not assert purity for general smooth pairs or identify the ordinary filtration with Deligne's logarithmic filtration for open varieties.
