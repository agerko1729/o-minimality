# The form-degree filtration

[`PureForms.verified`](../PeriodPureForms.lean) constructs the decreasing
filtration by differential form degree for the ordinary relative algebraic
de Rham complex of a finite weighted diagram. This includes the
[affine Čech diagram](../PeriodAlgebraicBundleCech/Class.lean) of a scheme
pair. A cochain in step $p$ has no components of form degree below $p$.
The degree of the chart intersection or diagram vertex is counted in
the total degree $k$.

* [Filtration](Filtration.lean) gives steps on cohomology, with $F^0$
  the whole space and $F^{k+1}=0$. The steps are submodules over the
  base ring. Pullback of the diagrams, including change of base, takes
  each step into the corresponding step.
* [Connection](Connection.lean) proves Griffiths transversality for
  the existing Gauss–Manin connection. In a submersive coordinate
  presentation each coordinate derivative takes $F^p$ into
  $F^{p-1}$. The proof lifts the filtered cocycle to absolute forms,
  takes its differential and removes one base differential.
* [Integration](Integration.lean) maps the filtration of the absolute
  forms to the complex dual of ordinary singular diagram homology.
  Integration and the resulting subspaces are independent of the
  affine algebra presentations of the nodes. Pullback preserves the
  steps. For smooth nodes integration is a filtered isomorphism.

The filtration here is the ordinary form filtration. For an open
variety a mixed Hodge filtration generally requires logarithmic forms
on a compactification. Local freeness of the filtered pieces, strictness
of the differential, opposition and polarizations require separate
arguments.
