# Stokes' theorem on compact complex curves

`SharpPeriods.PureSurface.verified` constructs a finite smooth partition of unity subordinate to holomorphic coordinate charts on a compact Hausdorff space. For a real $C^1$ one-form given by compatible local covectors, it proves that the integral of its exterior derivative, computed in these charts with the partition, is zero.

`Calculus` identifies the real Jacobian of a holomorphic change of coordinates as the squared absolute value of its complex derivative. It computes the derivative of $du+f\,dg-g\,df$ as $2\,df\wedge dg$. `Plane` proves integration by parts with compact support. `Chart` and `Weights` construct scalar cutoffs and normalize a finite family of bump functions. `Exchange` proves the change-of-variables formula on chart overlaps. The entry module sums these formulas to cancel the derivatives of the partition.

The resulting obstruction is useful for detecting cohomology. If the local exterior derivative is everywhere nonnegative, then through each point there is a chart in which its density is zero there. All derivatives, supports and integrals refer to actual functions in complex coordinates.
