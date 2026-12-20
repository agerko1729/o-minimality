# Weight, Hodge and specialization filtrations

`SharpPeriods.SpecializationFlags.verified` applies to specified graded-polarizable data on a smooth geometric realization. It includes the intrinsic graph-specialization certificate for general vector bundles.

`Split` constructs, on each affine open, a projection onto each weight step that preserves every Hodge step. The proof uses projective lifting and the subbundles realizing the Hodge steps on the weight quotients. The projections need not be horizontal.

`Compatible` prolongs these projections to the graph. They preserve both sides of every V-jump for every regular function because the canonical filtration is obtained by tensoring the scalar filtration. The theorem proves the intersection and sum identities expressing compatibility of the three filtrations. The action of the graph coordinate on positive steps is bijective also after intersection with either of the imposed coefficient flags or both. Differentiation in the normal direction and along algebraic vector fields respects the shifted Hodge indices.

`Theorem` proves finite generation over the coordinate ring within each graph Hodge step, exhaustiveness, an upper cutoff and generation in sufficiently low descending indices by the normal derivative. The Hodge index of the coefficient of ∂ₜʲ is p+j+1 in this convention for left differential modules.

The mixed Hodge structures and the weight and Hodge subbundles are inputs. The filtration and its compatibility with these subbundles are proved.
