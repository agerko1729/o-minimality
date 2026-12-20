module

public import PeriodPureGerms.Open

@[expose] public section

/-! # Integration of germs on arbitrary singular simplices -/

noncomputable section
open Set CategoryTheory Filter
open scoped Classical Topology
namespace SharpPeriods.PureGerms
open Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal
variable {X Y:TopCat.{0}} {I:Type} {U:Set X} {f g:Raw X 1} {a b:X→ℂ}

structure Claims : Prop where
  primitives : ∀{X:TopCat.{0}}{a:X→X→ℂ},Coherent a → ∃!f:Raw X 1,diff f=0 ∧ ∀x,Near f x (a x)
  characterization : ∀{X:TopCat.{0}}{a:X→X→ℂ},(∀x:X,PurePotential.BasisAt x) →
    (Coherent a ↔ ∃f:Raw X 1,diff f=0 ∧ ∀x,Near f x (a x))
  openSet : ∀{X:TopCat.{0}}{U:Set X},IsOpen U → ∀a:X→X→ℂ,(∀x∈U,∀ᶠy in 𝓝 x,Same y (a x) (a y)) →
    ∃f:Raw X 1,ClosedIn U f ∧ ∀x∈U,Near f x (a x)
  natural : ∀{X Y:TopCat.{0}}(p:C(Y,X)){n:ℕ}{f:Raw X n}{u:V X n},Reads f u → Reads (pull p f) (map p n u)

theorem verified : Claims where
  primitives:=@glue
  characterization p:=⟨fun h=>(glue h).exists,fun ⟨_,_,h⟩=>coherent p h⟩
  openSet:=@glueIn
  natural:=@read

end SharpPeriods.PureGerms
