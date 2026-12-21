# Comparing the two constructions of Kneser's coordinate

[Paper](../paper.pdf) · [Lean statement](KneserHistoryQuestion.lean) · [Proof](KneserComparison.lean) · [O-minimality proof guide](../lean/PROOF.md) · [Review](../REVIEW.md)

**Which tetration does Lean name?** [`Short.Kneser.History.identification`](KneserComparison.lean) proves the closed proposition [`Identification`](KneserHistoryQuestion.lean). For the real [geometric coordinate](../lean/Short/KneserSpec.lean) $A$, the normalized Kneser coordinate is $\Psi=A+2$. On $t>-2$, [`Short.Kneser.T`](../lean/Short/UnconditionalStatement.lean) equals $\Psi^{-1}(t+2)$.

## What the statement compares

Lean calls the upper fixed point of the exponential $L$. The paper calls it $\zeta$. The region $\Omega^+$ is the nonreal upper part of the region between the chord and its exponential image. It includes both edges and omits the fixed point.

The proof constructs a normalized Koenigs function $\chi$, a branch $\psi$ of $\log\chi$ on $\Omega^+$ and a conformal map $\rho$ from the union of translated cells onto the upper half-plane. The shift rule is $\rho(w+L)=\rho(w)+1$.

For **every** such choice, $\rho\circ\psi=F+d$ on $\Omega^+$ for some real $d$, where $F$ is the geometric Abel map. Boundary limits on the entire real segment, including $1$, and the Abel equation determine the real continuation $A+d$. The limit at $-\infty$ is zero exactly when $d=2$. A map $\rho$ with that normalization exists.

The historical step is to compare the formal branch, domain and normalization with [Kneser's text, pp. 62–66](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=8). Sections 9.1–9.2 do this on paper. Lean checks the mathematical specification and bypasses the entire inverse $P$ and the Jordan curve argument in §9.1.

## Route through the proof

1. [Contraction](KneserContraction.lean) and [linearization](KneserKoenigs.lean) give $\chi(z)=\lim_n L^n(\log^{\circ n}z-L)$ for $z$ in the upper half-plane.
2. The sign of the imaginary part of [divided differences of the principal logarithm](KneserLogSlope.lean) gives [separation of the translated cells](KneserCells.lean). After adjoining the [real sides](KneserRealSides.lean), the [interior](KneserInterior.lean) is exactly the union of the nonreal cells.
3. [Transfer between tilings](KneserDevelopment.lean) constructs $\rho$. By [Schwarz's lemma](KneserUpper.lean), an automorphism of the upper half-plane commuting with translation by $1$ is a real translation. [Real continuation](KneserContinuation.lean) identifies the inverse.

## Rebuild and replay

Use Python 3.11+, [Lean 4.35.0](../../../lean-toolchain), the [root dependencies](../../../lake-manifest.json), `leanexport` and `leanchecker`. Run from the repository root.

~~~sh
python scripts/check_extensions.py kneser --replay
~~~

This builds the comparison, [audits the declarations](../../../scripts/AuditAdditions.lean) and replays the [target](targets.txt) with Lean's kernel. It permits only `propext`, `Classical.choice` and `Quot.sound`.

The [recorded export](../../../docs/extension-exports.sha256) is 344,089,373 bytes with SHA-256 `d420c6f0033783a1324803286d10fd187e82ec538bbac299efd700e239a54e2d`. Lean's kernel, `lean4lean` and `con-ron --verified` accepted the same export. The command above runs only Lean's kernel. See the [verification record](../../../docs/AdversarialReview.md) and the [separate checks for the o-minimality theorem](../README.md#rebuild-and-verify).
