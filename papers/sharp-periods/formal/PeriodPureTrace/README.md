# Trace of Kähler differentials

`SharpPeriods.PureTrace.verified` constructs an algebra-linear map from absolute Kähler differentials of a finite free algebra to its dual over the base. It takes a derivation `d` on the base and uses multiplication matrices `ρ` in a basis. The formula on generators is `dx ↦ (y ↦ tr(ρ(y) dρ(x)))`.

`Matrices` and `Connection` define the dual module action and prove the Leibniz rule by cyclicity of trace. `Invariant`, `Forms` and `Transition` prove compatibility with changes of basis and with an algebra map taking a basis to a basis after extension of scalars. A factor in the transformation law of the base derivation also multiplies the trace formula. Naturality holds for the de Rham forms and pullbacks used by the comparison theorem.
