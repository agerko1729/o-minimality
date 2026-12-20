# Integration in the comparison isomorphism

`SharpPeriods.GeometricEvaluation.verified` collects three statements.

* For an algebraic diagram, `integrates` evaluates the comparison map on an ordinary cycle with semialgebraic simplices. The answer is the sum of their integrals, with the coefficients of the cycle. `represents` constructs an ordinary cocycle with those prescribed values on the tame simplices.
* For a closed relative form on a smooth affine family with empty marking, `actual_period` evaluates the intrinsic scheme pairing in the categorical fiber. If a cycle is presented by a chain in a complex affine model of the fiber, the value is the integral of the base-changed form. The proof compares regular functions and their derivatives almost everywhere on each simplex.
* `tame_rep` gives a semialgebraic chain representing any absolute class of a complex affine algebraic set, in any degree including zero.
