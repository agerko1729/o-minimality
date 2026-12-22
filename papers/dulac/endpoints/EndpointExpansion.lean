import EndpointLanguage
import DulacOmin.Source

/-!
# Comparison of the endpoint expansions (Dulac, Appendix A.1)

The common domains may be chosen below arbitrary positive widths
and above arbitrary lower thresholds. Interpretation preserves
definability with parameters in every finite arity. It is one-way.
-/

namespace DulacOmin.EndpointExpansion

def Statement : Prop := Comparison sourceAtoms

theorem verified : Statement := comparison source_supply

/-- info: 'DulacOmin.EndpointExpansion.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verified

end DulacOmin.EndpointExpansion
