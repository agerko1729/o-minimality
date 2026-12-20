# Relative integral periods

`SharpPeriods.PurePairLattice.verified` computes the rank of relative H¹ and proves that its Betti lattice realizes every integer vector of puncture periods with sum zero.

* `Integral` proves in arbitrary degree that the Betti lattice of a pair consists exactly of the classes represented by integer-valued relative singular cocycles. In degree one, every ordinary closed cochain vanishes on constant simplices, so forgetting a discrete marking maps the integral lattice onto the ordinary lattice.
* `Joined` shows that deletion of finitely many points preserves path connectedness of the curve. For a nonempty relative marking, paths from a chosen mark to all other marks give independent coordinates on the kernel of forgetting the marks.
* `curve` combines these results with the compact curve calculation and integral meridian theorem. For genus g, d punctures and m relative marks, the first relative Betti number is 2g + max(d − 1, 0) + max(m − 1, 0).
