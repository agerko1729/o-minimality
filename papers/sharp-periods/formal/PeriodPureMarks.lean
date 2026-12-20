module

public import PeriodPureMarks.Lattice

@[expose] public section

/-! # Betti classes across a finite set of punctures -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMarks
open PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}

structure Claims : Prop where
  exists_system : ∀{X:TopCat.{0}}[RegularSpace X][T1Space X](A:Atlas X)(M:Finset X),Nonempty (System A M)
  exact_sequence : ∀{X:TopCat.{0}}{A:Atlas X}{M:Finset X}(S:System A M),
    Injective (res M) ∧ S.periods.ker=(res M).range ∧
    (∀v,res M v∈RelativeBetti.lattice (P (Space M)) 1 ↔ v∈RelativeBetti.lattice (P X) 1) ∧
    (∀u∈RelativeBetti.lattice (P (Space M)) 1,∀x,IntVal (S.periods u x)) ∧
    (∀u x,S.periods (conjugation (Space M) 1 u) x=Star.star (S.periods u x)) ∧
    (∀T:System A M,S.periods=T.periods)

theorem verified :Claims where
  exists_system:=@select
  exact_sequence S:=⟨S.injection,S.kernel,S.lattice,fun _ h=>S.integers h,S.real,S.choice⟩

end SharpPeriods.PureMarks
