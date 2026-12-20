# Local monodromy of relative Betti groups

The audit target is `SharpPeriods.RelativeBetti.Monodromy.verified : Claims`.

For a geometric scheme pair on a smooth base, `geometric P f h γ` proves one `Conclusion` about the action of the loop `γ` mapped into the base by `f`. The pair carries the stability condition of `GeometricPeriods.Pair`. This condition is available for all degrees after restricting any finite family of finite-type pairs to the common smooth strata of `PerversePeriods.simultaneous`. The continuous map from the punctured disc need only agree near zero with an algebraic meromorphic germ in one affine open. The loop may be based anywhere on the disc and have any winding number. `place` produces such discs for a field-valued point at a curve trait, including valuations at infinity. The point need not extend over the valuation ring.

## Which operators satisfy the bound?

Write $r$ for the complex dimension of the actual relative singular homology of the fiber, also the rational rank of the derived cohomology stalk. For every operator below, Lean proves
$$

(T^{e(r)}-1)^r=0.
$$

- `cycles` is transport of relative singular homology with complex coefficients. The two cycles have the same image in relative homology of the pair over the path. `forms` is the inverse dual.
- `moveQ` acts on the rational cohomology stalk of the actual derived direct image of the shifted relative cone. `cohomMove` acts on rational singular cohomology. `move_iff` and `cohom_iff` characterize both by restriction of one rational singular cohomology class on the pair over the path.
- `moveZ` acts on integral singular homology and satisfies the bound modulo torsion. `integer_iff` characterizes this transport by equality of the endpoint images, even before removing torsion. On the whole integral group, with torsion subgroup of cardinality $t$, the proved bound is $(T^{t! e(r)}-1)^{r+1}=0$.
- `Bound.weights` applies to transport on any supplied parallel weight subquotient. With rational graded data, `Bound.graded` uses the rank of that subquotient in both places in the formula.

## Why the exponent works

The positive integer $e(r)$ is the least common multiple of **all** positive $d$ with $\varphi(d)\le r$. The finite calculation in `exponent` takes the lcm of those $d$ in $[1,2r]$, with empty lcm 1. Every positive prime power dividing an admissible order has totient at most $r$ and is itself at most $2r$. The full order can be larger. For example, $\varphi(6)=2$ and $6>4$, but $2$ and $3$ already contribute the required factors. `controls` and `exponent_dvd` prove the precise lcm characterization.

## Proof and scope

`chart_near` finds a differential chart at the generic point of the arc. The canonical regular algebraic comparison supplies the curve test, and a fundamental solution exists on the logarithmic covering. `cycles_deck` identifies the deck matrix with actual cycle transport in its frame. The integral Betti lattice gives an integral characteristic polynomial. Cyclotomic degrees and the characteristic polynomial give the bound. Path lifting and homotopy invariance extend it to every winding number. No Hodge filtrations, polarization, differential frame, compactification, or monodromy assumption are needed for the whole-fiber result. It is a local monodromy theorem at algebraic punctures. It imposes no such identity on general loops in the base.
