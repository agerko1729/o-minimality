# Reading the Lean proof

**Which statement is live?** The comments in the archived [Abel statement](AbelFormalization/Statement.lean#L5-L9) and [above its goal](AbelFormalization/Statement.lean#L102-L108) name `AbelFormalization.mainTheorem`. That proof pointer applies to the [shifted-exponential project](https://github.com/archernikov/abel-formalization/tree/acf1a5a138aa966e1380e4af3100e6c286d00fe6). The local [induction file](AbelFormalization/WilkieSection4LiteralZeroInduction.lean) stops at a tower lemma. Here [`E`](AbelFormalization/Basic.lean#L25) is ordinary exponentiation. Even byte-identical files can refer to different mathematics through their imports. The [source inventory](UPSTREAM.md) preserves the original notice. The [upstream attribution](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md) credits **Artem Chernikov, Elliot Kaplan and Adele Padgett** jointly.

Start with [`KneserChallenge.Statement`](CrossCheck/Challenge.lean). This file imports only Mathlib. It specifies the real Abel coordinate $\Psi$ by requiring $\Psi(1)=2$ and an injective holomorphic extension satisfying the Abel equation across the edges of Kneser’s region. It asserts existence and uniqueness, then names $T(t)=\Psi^{-1}(t+2)$ for $t>-2$ and zero elsewhere. The o-minimality conclusion allows arbitrary first-order formulas with real parameters, the full exponential and every restricted analytic function.

[`KneserChallenge.verified`](CrossCheck/ChallengeProof.lean) proves this statement using [`Short.Kneser.realization`](Short.lean). The latter joins two arguments that can be read separately. Section numbers below refer to the [paper](../paper.pdf).

## Preservation for an arbitrary real solution (§§2–6)

The [full logarithmic descent](https://github.com/agerko1729/o-minimality/blob/ea4afbbb90e1995be5d40e1cccc246f72c2b37a9/papers/kneser/paper.pdf#page=37) follows the proof below. Section 6.2 gives a [shorter height argument](../jets/KneserFinite.lean) using Boshernitzan’s growth estimates. To deduce o-minimality of Kneser’s expansion from preservation alone, use [Satz 9 and its normalization](https://gdz.sub.uni-goettingen.de/download/pdf/PPN243919689_0187/LOG_0008.pdf#page=12). The complex identification tests what function the formal specification picks out.

The file containing [`Short.Full.RealTheorem`](Short/FullStatement.lean) defines the language and states the assumptions on $T$. [`Short.Full.real_tetration_oMinimal`](Short/Results.lean) proves the theorem. Check that `AnalyticAt` is imposed on the whole function at both endpoints of $[0,1]$. The chosen interpretation of the unary symbol discards all values at heights $t\le -2$.

1. **Reduction.** [Invert $T$](Short/TetrationReduction.lean) to obtain a real Abel function $A$. [`Short.oMinimal_of_regularZeros`](Short/Language.lean) reduces definability with quantifiers to finiteness of nonsingular zeros. [`Short.Full.fromGraph`](Short/Full.lean) transfers the result from graphs to total function symbols.
2. **Induction.** [`Short.regular_zeros`](Short/Regular.lean) inducts on the number $m$ of unbounded arguments. Arguments that stay close after fixed numbers of logarithms can be combined. In the remaining case, [`Short.separated_rank`](Short/SeparatedRank.lean) compares two heights of ideals. With $p$ bounded variables, [Hermite interpolation and Jacobian rank](Short/HermiteRankInput.lean) give height at least $p+m$ for exact relations.
3. **Contradiction.** [`Short.rank_step`](Short/RankStep.lean) takes a logarithm of the largest argument. Once the [coefficient ideals stabilize](Short/DescentQuotient.lean), [`Short.Descent.orbit_stabilizes`](Short/Descent.lean) controls one polynomial by its weights. [Lie elimination](Short/DescentLie.lean) and [cancellation](Short/DescentRecurrent.lean) remove the repeatedly selected derivative blocks. [`Short.rank_bound`](Short/RankBound.lean) gives height strictly below $p+m$ even for the larger ideal of relations smaller than every inverse power of the scale.

**Comparison with the source.** In the September formalization of the
shifted equation, [derivative transport](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/AbelFormalization/Stirling.lean)
uses the same signed Stirling coefficients. Section 5.1 explains the
changes in scale and in the domains of iterated logarithms. Compare
the source's [groups of arguments with bounded differences of Abel
values](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/AbelFormalization/RestrictedAllUnboundedClusterSetup.lean),
[stabilization of a sequence of ideals](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/AbelFormalization/TerminalReindexedNoetherianDescent.lean)
and [backward transfer of lower bounds](https://github.com/archernikov/abel-formalization/blob/acf1a5a138aa966e1380e4af3100e6c286d00fe6/AbelFormalization/HermiteRankAllClusterBackwardContradiction.lean)
with steps 2–3 above.

## Identifying the function (§§7–9)

[`Short.Kneser.map_exists`](Short/KneserConstruction.lean) assembles the [contraction on the chord](Short/SeamFixed.lean), [holomorphic extension](Short/SeamSymmetry.lean), [vertex estimates](Short/UnivalenceDivergence.lean) and [tiling argument](Short/Univalence.lean). [`Short.Kneser.map_unique`](Short.lean) gives uniqueness on the specified region.

The project normalizes $A=\Psi-2$. [`Short.Kneser.GraphTheorem`](Short/KneserSpec.lean) by itself permits an empty graph when no coordinate exists. The [joint theorem statement](Short/UnconditionalStatement.lean) asserts that the coordinate exists, identifies its inverse graph at every real pair and gives o-minimality in both presentations. The challenge proof shifts back to $\Psi$ and checks the interpretation of each symbol.

## Differences from the paper (§10)

Lean proves the finiteness and complement results used in §3. It compares scales in an ultrapower, uses contour interpolation and extracts a monomial in first derivatives from the ideal generated by the stabilized polynomial. The paper uses subsequences, real divided differences and a direct calculation on the polynomial. For uniqueness, Lean compares [two tilings](Short/KneserTransition.lean) and applies the [identity theorem at infinity](Short/KneserRigidity.lean).

## Related theorems

[`Short.Kneser.History.identification`](../formal/README.md) compares the geometric solution with the mathematical construction specified in §9. The branch convention, interior of the cell union and normalization should be compared with Kneser's text.

[`KneserScope.simultaneous`](../checks/Simultaneous.lean) proves that two definable partial graphs of normalized solutions in any o-minimal structure must coincide on $(-2,\infty)$. Two further tests of Kneser’s forward equation in the latter file take the backward equation and upper-half-plane injectivity proved by [`Linearizes.injective`](../formal/KneserKoenigs.lean).

The [finite-depth proof](../jets/KneserFinite.lean) derives the strict height bound from the stage hypotheses by adjoining reciprocal growth rates. The [localized calculation](../checks/Simultaneous/Height.lean) takes additional inputs. The [vertex limit](../supplement/KneserVertex.lean) is Proposition 8.1. Optimality of the depth cutoff and the chord, finite-valence, series and interior-injectivity tests in Appendix A remain written. See the [separate commands](../README.md#rebuild-and-verify).

This proof adapts the shifted-exponential argument of [Artem Chernikov, Elliot Kaplan and Adele Padgett](https://github.com/archernikov/abel-formalization/blob/8edcec87696bda6a7253221a3007da97d1db4b65/README.md). The [source inventory](UPSTREAM.md) preserves the sole credit to Chernikov in the revision used for the release. See the [dated attribution](../README.md#sources-and-status).
