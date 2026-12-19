# Single-valued outputs of flat systems

[`Continuation.verified`](Criteria.lean) gives uniform bounds on
a principal algebraic open. The alternatives are a logarithmic
extension with the stated residue condition, a tame transverse
model, and arithmetic nilpotence. A Fuchs condition suffices
for the transverse alternative.

[Transport](Paths.lean) allows every path from a point to start at
the same chosen vector there. Only the output at the other end has
to agree with the specified branch. The full vector can change
after a loop. On each connected piece of a semialgebraic cut,
[paths](Components.lean) exist and a [constant vector](Constants.lean)
in the local frame produces the desired outputs. The proof also
allows a [definable readout](Readout.lean), auxiliary coordinates
and a [finite cover](Cover.lean). The resulting
[language](Language.lean) may be adjoined to the realized periods
without changing the simultaneous graph estimates.
