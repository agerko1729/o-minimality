# The degree-one logarithmic Hodge step

For a conformal atlas `A` and finite set of points `M`, `SharpPeriods.PureLogarithm.flag A M` consists of the ordinary Betti classes with locally holomorphic primitives, allowing an added multiple of a branch of the logarithm of the centered coordinate at each mark. All representatives are ordinary singular cocycles on the complement.

`verified.logarithmic` proves that the local condition is equivalent to integration of a differential which in a neighborhood of each mark has the form

\[
  \left(g(z)+\frac{c}{z-a}\right)dz
\]

with \(g\) holomorphic and \(a\) the coordinate of the mark. Away from the marks, the pole coefficient must be zero. `density` accounts for the derivative of each change of coordinates. Every such differential integrates to an ordinary singular cocycle, unique on the complement. Its meridian period is \(2\pi i c\). In particular, the analytic residues are determined by the class.

Restriction from the compactification is strict for the first Hodge step. The part of the logarithmic step with all meridian periods zero is precisely the image of the holomorphic periods of the original curve. These assertions do not presuppose the existence of a differential with prescribed residues.
