# Primitive Hodge structures and monodromy bounds

For an accepted variation on the relative cohomology of a pair, `verified` characterizes both boundary tests by a unique limit on each disc. `Full` includes the strict comparison on the original disc and the polarized primitive decomposition from [PrimitiveDisc](../PeriodPrimitiveDisc/README.md).

`Grade.construct` builds the pure Hodge structure on the primitive quotient for each original weight and every primitive degree $j$. The Betti lattice determines its real structure, the limiting Hodge flag determines its filtration, and the original polarization and monodromy determine its Hermitian form. The structure with these data is unique. The integral denominators are controlled on each quotient.

If a weight grade originally has Hodge indices in $[a,a+n]$, its degree $j$ primitive quotient has indices in $[a+j,a+n]$. It vanishes for $j>n$, and $N^{n+1}$ vanishes on the original grade. If all the Hodge indices lie in $[a,b]$, the limiting weights lie in $[2a,2b]$. `Whole` bounds the logarithm on the entire stalk and proves $(T^e-1)^{b-a+1}=0$ over both $\mathbb Q$ and $\mathbb C$ whenever $T^e$ is unipotent and $b\ge a$. It applies with any such exponent. The conclusion uses the two disc tests. It does not establish them for every pair.
