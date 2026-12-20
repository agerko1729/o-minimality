module

public import PeriodPureBott.Classes

@[expose] public section

/-! # The untwisted diagonal Čech computation for forms on projective space. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureBott
open Koszul
open PureEuler PureTwists PureBott.Diagram
variable {ι : Type} [LinearOrder ι] [Fintype ι] {S T U' : Face ι} (n : ℕ)
attribute [local instance] addV modV addY modY addZ modZ

structure Claims : Prop where
  middleTerm : ∀(ι : Type) [LinearOrder ι] [Fintype ι] (n : ℕ),0<n → n<Fintype.card ι →
    (middle (ι:=ι) n).Acyclic
  diagonal : ∀(ι : Type) [LinearOrder ι] [Fintype ι] (n : ℕ),n<Fintype.card ι →
    ∃v,(forms (ι:=ι) n).Generator n v
  connection : ∀(ι : Type) [LinearOrder ι] [Fintype ι] (n : ℕ) (z : Space (Z (ι:=ι) n)),
    (forms n).Generator n z → n+1 < Fintype.card ι →
    ∃v,(forms (ι:=ι) (n+1)).Generator (n+1) v ∧
      line (fun j : Face ι => upper j (n+1)) v = (middle (ι:=ι) (n+1)).d (line (sectionMap (ι:=ι) n) z)

theorem verified : Claims := ⟨fun _ _ _ => acyclic,fun _ _ _ => generator,fun _ _ _ n _ => connect n⟩
end SharpPeriods.PureBott
