# The logarithmic frame of a disc equation

`SharpPeriods.BoundaryDisc.verified : Claims` collects the results.
They concern a genuine invertible fundamental solution \(Y(w)\)
on \(\operatorname{Re} w<c\) with \(z=\exp w\) and
\(Y(w+2\pi i)=Y(w)M\). The original equation is
\(\partial_w Y=A(\exp w)Y\). The development includes rank zero.

[Deck](Deck.lean) identifies the unique nilpotent \(B\) with
\(\exp(2\pi i B)=M\) as \((2\pi i)^{-1}\log M\), when \(M\) is
unipotent. The matrix \(U(z)=Y(w)\exp(-w B)\) descends to the
punctured disc, is invertible and analytic there, and satisfies
\(z U'=A U-U B\). If \(A\) is continuous at the origin, a
sufficiently large integral power of \(z\) times \(U\) is bounded.
The proof uses a radial energy estimate and Riemann's removable
singularity theorem.

[Theorem](Theorem.lean) allows a meromorphic change of frame
before applying the estimate. `controlled_of_frame` constructs
this change from a full stable lattice on a curve. Along each
algebraic meromorphic arc of a system satisfying `CurveTest.Test`,
some finite power substitution makes the monodromy unipotent.
Every such substitution works. Further substitution \(z\mapsto z^k\)
scales the residue by \(k\) and pulls back the single-valued frame
exactly. No boundedness of \(Y\) is assumed.

This group treats unipotent monodromy, including after ramification.
The sign convention is that the connection acts on row sections by
\(z\partial_z+(\cdot)A\). The monodromy on horizontal rows is
contragredient to the deck action on the columns of \(Y\).
