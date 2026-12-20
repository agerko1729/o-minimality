# Split coherent cohomology over the projective line

Theorem `SharpPeriods.PureLaurent.verified` computes the kernels and cokernels of a finite direct sum of two-chart Laurent twist differentials. Taking the dual degrees and subtracting two exchanges the two dimensions. When a curve's functions and one-forms admit these two coordinate descriptions and the space of global functions has dimension one, this gives the four row dimensions needed for the integral Hodge theorem.

The sequence of weights \(0,-d,\ldots,-md\) with \(d>0\) gives a one-dimensional kernel and a cokernel of dimension \(g\), where \(2g=m((m+1)d-2)\). The module `Twists` constructs both the kernel and the cokernel coordinates. The main module records the coordinate hypotheses and derives the genus formula.
