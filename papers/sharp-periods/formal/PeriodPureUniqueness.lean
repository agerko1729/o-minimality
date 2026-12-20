module

public import PeriodPureUniqueness.Cochains

@[expose] public section

/-! # Uniqueness of the integrating cocycle on open curves -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureUniqueness
open PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable (S:PureMarks.System A M) {u:PureMarks.H M}


structure Claims :Prop where
  integrals :∀{X:TopCat.{0}} [CompactSpace X][T2Space X]{A:Atlas X}{M:Finset X}{u:PureMarks.H M}{f g:Raw X 1},
    ReadsIn M f u → ReadsIn M g u → Log A M f → Log A M g → raw (W M) f=raw (W M) g
  compact :∀{X:TopCat.{0}} [CompactSpace X][T2Space X]{D:Atlas X}{f:Raw X 1},Reads f 0 →  Has D f → f=0

theorem verified :Claims where
  integrals:=uniqueness
  compact:=compact

end SharpPeriods.PureUniqueness
