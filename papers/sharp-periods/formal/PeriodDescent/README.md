# Restriction of scalars for arithmetic differential modules

`SharpPeriods.Descent.verified` collects arithmetic descent, realization on an ordinary principal open, and period graph definability on a smooth algebraic stratum above such an open.

* `restrict_arithmetic` transfers global nilpotence along any finite extension of the complex rational function field. A finite integral table controls all coordinates. `detect_separable` uses the simple-root identity for the minimal polynomial to kill the prime derivative of the algebraic basis modulo each prime. No discriminant, integral basis or nilpotence index for the restricted system is input.
* `Realization.nilModel`, `Realization.fuchs` and `Realization.uniform` connect the result to the Katz criterion, projective alterations and analytic cost estimates. The matrix order is the original rank times the degree of the field extension.
* `Generic.derivative` proves specialization of the field derivation in implicit étale coordinates. `Algebraic.rule` proves the intertwining identity for both bases. `Germs.push` constructs local ordinary germs. The large system has a rational recovery map.
* `principal_graphs` chooses both auxiliary frames and the exceptional polynomial. `Intrinsic.open_graph` also proves integrability on the whole original patch. `Single` needs only a common starting class and an endpoint pairing independent of the path. The parameter relation may be any semialgebraic set.

The input is the smooth patch with its generic field, finite over the parameter field, original regular connection entries, and global nilpotence of that original differential module. The principal-open graph conclusion here excludes the zeros of one nonzero polynomial in the étale parameters. No compactification or condition on singularities or monodromy is imposed.
