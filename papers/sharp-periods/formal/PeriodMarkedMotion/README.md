# Transport for moving marked lines

[Theorem.lean](Theorem.lean) gives the grouped target `SharpPeriods.MarkedMotion.verified`. The base is any topological space. All finite poles and marks are ordered, continuous and distinct at every fiber. Infinity is also removed.

[Product.lean](Product.lean) constructs local products for the actual pair. [Class.lean](Class.lean) and [Path.lean](Path.lean) work on the whole pullback of the pair along an interval. Restriction of a single relative cohomology class computes the transport, including the sign. The classes from the marks are horizontal. A logarithmic class changes by subtracting the periods of the ratios of marked differences times the corresponding marked classes. This is the inverse dual of cycle transport.

[Logs.lean](Logs.lean) computes integral changes of Betti basis. Any continuous logarithms of the ratios give a frame of horizontal sections on any pullback of the base. No product coordinates are required as input.
