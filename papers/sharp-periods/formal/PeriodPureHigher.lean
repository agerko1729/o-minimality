module

public import PeriodPureHigher.Obstruction

@[expose] public section

/-! # Vanishing of the second cohomology after puncturing a compact curve -/

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

open PureMarks
variable {A:Atlas X}{M:Finset X}(S:System A M){x:X}(j:x∈M)

structure Claims :Prop where
  disk :∀{X:TopCat.{0}}(D:Disk X){n:ℕ}(f:Raw X (n+2)),In D.U f → Exact D.U f
  punctures :∀{X:TopCat.{0}}[RegularSpace X][T1Space X] (_A:Atlas X)(M:Finset X)(k:ℕ),
    Function.Surjective (cut (W M) (k+2))
  obstruction :∀{X:TopCat.{0}}[CompactSpace X][T2Space X] (_A:Atlas X)(x:X),
    ∃v:V X 2,v≠0 ∧ cut (W {x}) 2 v=0
  vanishing :∀{X:TopCat.{0}}[CompactSpace X][T2Space X][Module.Finite ℂ (V X 2)] (_A:Atlas X)(M:Finset X),
    Module.finrank ℂ (V X 2)=1 → M.Nonempty → Subsingleton (V (Space M) 2)

theorem verified:Claims where
  disk D _ _ h:=disk D h
  punctures A M k:=surj A M k
  obstruction A x:=obstruction A x
  vanishing A M h t:=vanishing A M h t

end SharpPeriods.PureHigher
