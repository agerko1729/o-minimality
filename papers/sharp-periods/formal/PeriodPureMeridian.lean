module

public import PeriodPureMeridian.Generator

@[expose] public section

/-! # Integral periods around a puncture -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}

structure Claims : Prop where
  meridian : ∀{X:TopCat.{0}}(D:Disk X),
    Bijective (D.period Subset.rfl) ∧
    (∀u,u∈RelativeBetti.lattice (P (Part D.U)) 1 ↔ IntVal (D.period Subset.rfl u)) ∧
    (∀u,D.period Subset.rfl (conjugation (Part D.U) 1 u)=Star.star (D.period Subset.rfl u))
  residue : ∀{X:TopCat.{0}}(D:Disk X)(f:Raw X 1)(c:ℂ),ClosedIn D.U f →
    ((∃a:X→ℂ,∀x∈D.U,Near f x (a+c • D.germ x)) ↔ D.read f=c*Disk.unitPeriod)
  logarithm : ∀{X:TopCat.{0}}(D:Disk X),ClosedIn D.U D.differential ∧ D.read D.differential=Disk.unitPeriod ∧
    ∀b,Pulls D.differential (D.branch b) (D.side b).target

theorem verified : Claims where
  meridian D:=⟨D.bijective,D.integers,D.real _⟩
  residue D _ _ h:=⟨fun ⟨_,k⟩=>D.detect h k,fun t=>by
    have p:=D.near h
    rwa [Disk.coeff,t,mul_div_cancel_right₀ _ Disk.unitPeriod_ne_zero] at p⟩
  logarithm D:=⟨D.closed,D.computes,D.onSide⟩

end SharpPeriods.PureMeridian
