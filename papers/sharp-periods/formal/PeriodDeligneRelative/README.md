# Support and form filtrations for the geometric connection

`SharpPeriods.DeligneRelative.verified` uses any finite relative affine diagram with an outer level on each node, nondecreasing on arrows and bounded by the total diagram level. In degree k the weight candidate Wᵢ is represented by cochains supported on outer levels at least k−i. The Hodge candidate Fᵖ starts in form degree p.

For a smooth relative diagram with a free Gauss–Manin frame, every derivation of the base preserves Wᵢ and carries Fᵖ into Fᵖ⁻¹. The proof lifts a cocycle to absolute forms and computes the connecting operator on representatives. It uses the transversality result for ordinary differential forms in `PeriodPureForms`. Interpreting these candidates as a mixed Hodge structure further requires a geometric comparison on the fibers.
