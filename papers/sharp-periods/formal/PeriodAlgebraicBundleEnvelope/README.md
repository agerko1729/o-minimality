# Base change of polynomial presentations

`SharpPeriods.AlgebraicBundleEnvelope.verified` relates the completed complex of a compatible polynomial presentation to the ordinary relative Kähler complex of the original affine diagram. The input diagram has zero defining ideal at each node and may have singular coordinate algebras.

`terms` tensors its coordinate rings and arrows. `extend` gives compatible generators and `ideal` computes the defining ideal of each new polynomial presentation, even under nonflat changes of base. `agrees` proves that restriction of classes to the diagram commutes with the extended presentation.

`slice` proves the principal short exact sequence without a smoothness condition on the support. `degree` handles localization when the supports satisfy the recursive condition `AlgebraicBundleMotion.Supported` involving closed unions and contractions.
