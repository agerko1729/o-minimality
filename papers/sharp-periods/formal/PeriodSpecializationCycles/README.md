# Differential modules on a hypersurface

`SharpPeriods.SpecializationCycles.verified : Claims` identifies
the differential modules obtained as the kernel and cokernel of
unipotent variation. It uses the
[horizontal exact sequence](../PeriodSpecializationExact/README.md)
without any ambient finite-rank assumption.

* `Represent` identifies the module on the hypersurface with
  the kernel of the equation on a rational graph grade. It
  matches the tangential actions in these two descriptions.
* `Diagonal.horizontal` lifts vector fields on the hypersurface to
  show that variation respects the connection.
* `Cokernel.equiv` identifies a differential cokernel with the
  quotient by the equation. `Cokernel.pullback` proves
  horizontal tensor base change.
* `Kernel.equiv` identifies a differential kernel with the
  ambient sections killed by the equation. `Kernel.tor`
  identifies the induced action using tangential fields
  annihilating the equation.

These calculations are on the underlying modules. They give the
two degrees of restriction by a principal non-zero-divisor.
