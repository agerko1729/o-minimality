# Singular representatives of integrated closed one-forms

`SharpPeriods.PureLocal.verified` identifies the first step on absolute degree-one Betti cohomology with an explicit condition on ordinary singular cocycles. It works for Čech diagrams and for any smooth separated quasicompact scheme over the complex numbers with an empty marked subspace and the specified affine cover. A class in the first step has a single ordinary cocycle that equals integration on every tame edge of each affine chart. Under any regular pullback to a smooth coordinate sheet, on a neighborhood of every point its value on **every continuous edge** is the difference of a holomorphic primitive at the endpoints. The partial derivatives of the primitive recover the algebraic one-form exactly.

* `Representative` compares algebraic integration with the augmentation of the singular cochain complex and glues the resulting degree-zero correction.
* `Primitives` uses the holomorphic Poincaré lemma on smooth coordinates. A comparison of tame chains with ordinary chains extends the endpoint formula to arbitrary continuous edges.
* The main module proves uniqueness of the period class by subdivision in the affine cover. It transfers the characterization to the intrinsic form-degree filtration using `DeligneCech`.

The converse includes the given closed algebraic form and the equality with its integrals. This theorem does not assume that all holomorphic functions are algebraic.
