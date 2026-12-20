module

public import PeriodPurePole.Remove

@[expose] public section

/-! # Intrinsic logarithmic classes and periods -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {B:Atlas X}(h:PureLogarithm.Compatible A B) (k:PureLogarithm.Compatible B A)

structure Claims : Prop where
  invariance : ∀{X:TopCat.{0}}{A B:Atlas X},PureLogarithm.Compatible A B→PureLogarithm.Compatible B A→
    ∀(M:Finset X),flag A M=flag B M ∧ ∀(S:PureMarks.System A M)(T:PureMarks.System B M),S.periods=T.periods
  ramification : ∀{f g:ℂ→ℂ}{z:ℂ}{n:ℕ},Order f z n →AnalyticAt ℂ g z→
    Simple (fun y=>g y*(deriv f y/f y)) z (g z*n)
  removable : ∀{X:TopCat.{0}}{A:Atlas X}{M:Finset X}{b v:X→ℂ},Weak A b v→(∀y∈W M,v y=0) →
    ∃a,LogForm A M a v ∧ ∀y∈W M,AnalyticAt ℂ (density A b y) (center A y)→a y=b y

theorem verified : Claims where
  invariance h k M:=⟨canonical h k M,periods h k⟩
  ramification h k:=h.log k
  removable h k:=remove h k

end SharpPeriods.PurePole
