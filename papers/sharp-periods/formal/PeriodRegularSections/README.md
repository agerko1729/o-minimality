# Individual algebraic sections of the period bundle

[Theorem.lean](Theorem.lean) gives `SharpPeriods.RegularSections.verified`. A choice of cohomology class in each fiber is the image of a global algebraic section exactly when its row coordinates on algebraic charts are holomorphic and are meromorphic at the missing point of every meromorphic arc. The representing section is unique, and can be recovered on every Zariski open.

[Local.lean](Local.lean) proves holomorphy for horizontal germs by pairing with a horizontal frame of the dual. [Scalar.lean](Scalar.lean) applies the projective arc criterion to the scalar and 1. [Gluing.lean](Gluing.lean) glues the regular sections over the original scheme. A pointwise independent finite family passing the test spans an algebraic subbundle.
