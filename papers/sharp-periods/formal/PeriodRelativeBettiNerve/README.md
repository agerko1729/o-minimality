# Singular Čech descent

The Čech nerve of a relation consists of tuples in one fiber. This group proves exactness of its augmented complex of ordinary complex singular chains under local geometric conditions. The main comparison uses a compact refinement and relative neighborhood deformations in the mixed fiber products. A continuous section of the original cover is unnecessary.

[Subdivision.lean](Subdivision.lean) and [Total.lean](Total.lean) prove that subdivision and its chain homotopy respect the horizontal maps. [Fiber.lean](Fiber.lean) reduces local exactness to filling over a fiber and shrinking the neighborhood. [Mixed.lean](Mixed.lean) proves `SharpPeriods.Hyperdescent.compactNerve` and `localNerve`. [Tame.lean](Tame.lean) constructs the required deformations for semialgebraic pairs. The scheme application is in [PeriodRelativeBettiSubmersion](../PeriodRelativeBettiSubmersion/README.md).
