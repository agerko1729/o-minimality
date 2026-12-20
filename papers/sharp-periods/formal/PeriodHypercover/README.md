# Smooth affine hypercovers of algebraic pairs

[Theorem.lean](Theorem.lean) exports `SharpPeriods.Hypercover.verified`.
For every morphism Y → X of finite-type complex schemes and every
finite order N, [Pair.lean](Pair.lean) gives two compatible augmented
simplicial diagrams. Degree zero is the augmentation. The other degrees
count vertices and are smooth affine schemes. All monotone maps occur,
including degeneracies. Coverage means the subsequence lifting
property in [Lifts.lean](Lifts.lean) for the matching map at every
positive degree. No claim of a proper or birational resolution is needed.

[Limits.lean](Limits.lean) represents compatible faces by a finite-type
scheme. [Matching.lean](Matching.lean) identifies its complex points
homeomorphically. [Filling.lean](Filling.lean) uses
[smooth affine sources](../PeriodSmoothCover/README.md) and adds the
marked generators to the ambient ones. [Degenerate.lean](Degenerate.lean)
factors each map missing a vertex through its image. The result is
independent of the injective factorization, which gives the simplicial
identities in [Simplicial.lean](Simplicial.lean).

[Universal.lean](Universal.lean) proves that the lifting property
survives every algebraic base change. [Base.lean](Base.lean) identifies
both augmentations and their map after base change. Smoothness over
the new base is a separate question.
