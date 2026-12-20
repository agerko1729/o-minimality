module

public import PeriodPureTate.Coordinates

@[expose] public section

/-! # The Tate polarization induced by integral periods -/

noncomputable section
open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureTate
open FiniteHodge RationalHodge
variable (ι:Type) [Fintype ι]


variable {ι} {V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} {h:Hodge.Full L} {B:Bil V}
open PureDegeneration
def step (V:Type) [AddCommGroup V] [Module ℂ V] (p:ℤ):Submodule ℂ V:=if p≤1 then ⊤ else ⊥

def tate (b:Positive h B):Polarized h 2 (step V) where
  depth:=0
  shift:=1
  weight:=rfl
  H:=FiniteHodge.pure b
  real:=rfl
  integral:=b.integral
  steps p:=by
    unfold step
    split
    · rw [show MixedStrictness.level 0 1 p=0 by unfold MixedStrictness.level;omega,MixedStrictness.tail_first]
    rw [show MixedStrictness.level 0 1 p=0+1 by unfold MixedStrictness.level;omega,MixedStrictness.tail_last]

structure Claims :Prop where
  dimensions :∀(ι:Type)[Fintype ι],Module.finrank ℂ (Plane ι)=Fintype.card ι-1
  bilinear :∀{ι V:Type}[Fintype ι][AddCommGroup V][Module ℂ V]{L:Set V}(h:Hodge.Full L)(f:V→ₗ[ℂ](ι→ℂ)),
    Injective f→(∀u∈L,∀i,∃n:ℤ,(n:ℂ)=f u i)→(∀u i,f (conjugate h u) i=star (f u i))→
    ∃P:Polarized h 2 (step V), P.H.B=form f

theorem verified : Claims where
  dimensions:=@dimension
  bilinear h f i k r:=⟨tate (positive h f i k r),rfl⟩

end SharpPeriods.PureTate
