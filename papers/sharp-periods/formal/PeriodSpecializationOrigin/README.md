# Specialization of smooth affine cohomology diagrams

`SharpPeriods.SpecializationOrigin.verified` groups the [arithmetic Weyl specialization theorem](../PeriodSpecializationNearby/README.md) and its geometric application. On an arbitrary smooth complex affine base with exact differential coordinates, take a finite affine diagram smooth over the base. In every degree, its relative de Rham differential module has canonical rational specialization on the graph of every polynomial in those coordinates. The arithmetic criterion and holonomicity hold on every grade.

`Origin` is the closure of these modules under differential submodules, quotients, extensions, adjoining an affine coordinate, the closed coordinate embedding, polynomial graphs, rational V-grades, one-axis direct image, and the kernel or cokernel of a normal coordinate. `Origin.regular` proves arithmeticity and holonomicity at every finite stage. `Origin.filtration` and `Origin.specialize` construct and iterate the graph specialization.

The diagram assertion is on the ordinary Kähler cohomology of the actual diagram. The closure is a class of differential module constructions. It does not postulate or construct Hodge structures, Betti nearby cycles, or an equivalence with Saito's entire category.
