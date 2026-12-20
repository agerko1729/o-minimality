# Algebraic stratification of relative scheme families

`SharpPeriods.RelativeBetti.Geometric.verified : Claims` gives a common finite algebraic stratification of the base of finitely many complex scheme pairs. Each morphism has finite-type complex source and target and a closed immersion specifying its relative part. The proof imposes no properness, separatedness or nonsingularity on the input schemes.

## The strata

A `Piece` is a smooth affine complex scheme with a genuine immersion into the original base and nonempty image. A `Partition` records disjointness, coverage of *all* Zariski points, and the frontier condition. The closure of a piece is a union of pieces. The proof works by Noetherian induction. On a reduced closed subset inside an affine chart, it extracts a nonempty smooth affine open where the required finite tests have constant zero patterns. It refines the remaining partition along the closure of each preceding piece.

## What is trivialized

`stratify_many` produces the stratification. For any continuous map from a contractible metric parameter space into the complex points of one stratum, `Supports` gives a finite open cover of the pullback family. Each member is homeomorphic to a product over the entire parameter space. In these coordinates the relative subset and membership in every other member of the cover are independent of the parameter. In particular every finite intersection and its relative part are products. The coordinate changes between different charts can vary with the parameter. The theorem does not assert a single homeomorphism trivializing the whole nonaffine family.

`Supports.restricted` gives the same assertion after arbitrary scheme-theoretic base change into a stratum. The geometric proof uses the complex-point fiber product homeomorphism and compatibility of the relative image. The finiteness and compactness instances for the base change are available under `open scoped SharpPeriods.RelativeBetti.Geometric`.

This result concerns the pair *after* restriction to a stratum. It makes no assertion identifying the stalks of a nonproper direct image on the ambient base with the cohomology of special fibers.
