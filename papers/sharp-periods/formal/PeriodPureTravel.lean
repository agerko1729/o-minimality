module

public import PeriodPureTravel.Local

@[expose] public section

/-! # Flatness of the cup pairing on the two geometric families -/

noncomputable section
open Set Function Filter CategoryTheory unitInterval
open scoped Classical Topology
namespace SharpPeriods.PureTravel
open PureMoving PureLink PureGerms PureCup
open Cycles.Chains Cycles.Transport
open RelativeBetti (Family pull)
open DeligneExcision (move)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S]{D:S→Set X}{x y:S}{γ:Path x y}

variable {A B:Type} [TopologicalSpace A][TopologicalSpace B]{G:Family S A}{F:Family S B}
open RelativeBetti.Monodromy (entry pathwise)
open CompactMotion.Marking (space markedPath clock)
open RationalHodge (along)
open RelativeBetti.Local (Stable)

variable (L:Marked G D)(R:Removed F D)(C:∀s,Pairing (D s))
  (k:Stable G)(l:Stable F){W:Type}(a:∀s,G.V 1 s→F.V 1 s→W)(ev:V X 2→W)

def Computes :=∀s u v,a s (pull 1 (L.arrow s) u) (pull 1 (R.arrow s) v)=ev ((C s).cup u v)

def Onto:=(∀s,Surjective (pull 1 (L.arrow s))) ∧ (∀s,Surjective (pull 1 (R.arrow s)))

theorem along_path (e:Computes L R C a ev)(t:Onto L R)(h:PureMoving.Local D)(γ:Path x y):
    Parallel k 1 γ l 1 a:=by
  apply parallel
  intro p
  obtain ⟨U,u,s⟩:=h p
  refine ⟨U,u,fun q δ z v w=>?_⟩
  obtain ⟨r⟩:=s q δ z
  obtain ⟨b,rfl⟩:=t.1 p v
  obtain ⟨c,rfl⟩:=t.2 p w
  rw [L.lower r k,R.upper r l,e,e,short]

variable {n:ℕ}
def marked (M:CompactMotion.Marking G X n):Marked G M.marked :=⟨M.coord,M.boundary⟩

theorem moving [T2Space X][CompactSpace X](A':PureDisk.Atlas X)(M:CompactMotion.Marking G X n)
    (P':Removed F M.marked)(H:∀s,Pairing (M.marked s))(e:Computes (marked M) P' H a ev)
    (t:Onto (marked M) P')(γ:Path x y):Parallel k 1 γ l 1 a :=
  along_path _ _ _ k l a ev e t (PureMoving.local_ A' M.mark M.distinct) γ

structure Claims :Prop where
  pairing:∀{X:TopCat.{0}}[T2Space X][CompactSpace X]{S A B:Type}[TopologicalSpace S]
    [TopologicalSpace A][TopologicalSpace B]{G:Family S A}{F:Family S B}(k:Stable G)(l:Stable F)
    {W:Type}(a:∀s,G.V 1 s→F.V 1 s→W)(ev:V X 2→W)
    {n:ℕ}(_A:PureDisk.Atlas X)(M:CompactMotion.Marking G X n)(P':Removed F M.marked)(H:∀s,Pairing (M.marked s)),
    Computes (marked M) P' H a ev →Onto (marked M) P'→∀{x y:S}(γ:Path x y),Parallel k 1 γ l 1 a

theorem verified :Claims where
  pairing:=by
    intro X _ _ S A B _ _ _ G F k l W a ev n A' M P' H e t x y γ
    exact moving k l a ev A' M P' H e t γ
end SharpPeriods.PureTravel
