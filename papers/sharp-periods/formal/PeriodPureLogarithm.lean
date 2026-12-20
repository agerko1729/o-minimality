module

public import PeriodPureLogarithm.Character

@[expose] public section

/-! # Logarithmic Hodge classes in degree one -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

structure Claims :Prop where
  logarithmic : ∀{X:TopCat.{0}}[T1Space X](A:Atlas X)(M:Finset X)(f:Raw X 1),
    Log A M f ↔∃b v,Integral A M b f ∧ LogForm A M b v
  representation : ∀{X:TopCat.{0}}[T1Space X]{A:Atlas X}{M:Finset X}(S:PureMarks.System A M)
    (b v:X→ℂ),LogForm A M b v→
    ∃u∈flag A M,(∃f,ReadsIn M f u ∧ Integral A M b f) ∧ ∀x:M,S.periods u x=v x*Disk.unitPeriod
  unique : ∀{X:TopCat.{0}}{A:Atlas X}{M:Finset X}{b:X→ℂ}{f g:Raw X 1},
    Integral A M b f→Integral A M b g→ClosedIn (W M) f→ClosedIn (W M) g→ raw (W M) f=raw (W M) g
  strict : ∀{X:TopCat.{0}}[T1Space X]{A:Atlas X}{M:Finset X}(S:PureMarks.System A M),
    (flag A M).comap (res M)=periods A ∧ flag A M ⊓ S.periods.ker=(periods A).map (res M)
  residue : ∀{X:TopCat.{0}}{A:Atlas X}{M:Finset X}(S:PureMarks.System A M)
    {f:Raw X 1}{u:PureMarks.H M},ReadsIn M f u → ∀(x:M)(v:ℂ),Local A M f x v→S.periods u x=v*Disk.unitPeriod

theorem verified :Claims where
  logarithmic _ _ _:=characterization
  representation S _ _ h:=simple S h
  unique h k c d:=unique h k c d
  strict S:=⟨strict S,kernel S⟩
  residue S _ _ h x _ p:=detect S h x p

end SharpPeriods.PureLogarithm
