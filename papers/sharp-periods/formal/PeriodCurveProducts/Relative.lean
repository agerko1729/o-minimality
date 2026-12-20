module

public import PeriodCurveProducts.Correction

@[expose] public section

/-!
# When the correction vanishes on the product marking
-/

noncomputable section

namespace SharpPeriods.CurveProducts

open Set Function CategoryTheory
open PathCocycles (Arc Closed Primitive)
open PathHomology (Returns Cocycle marked)
open Cycles.Transport (pair)
open scoped Classical Topology
set_option autoImplicit false

variable {X Y G:Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]
  {u:Arc (X×Y) → G}
variable {A:Set X} {B:Set Y}
structure Slices (A:Set X) (B:Set Y) where
  x : X
  y : Y
  left : B.Nonempty → x∈A
  right : A.Nonempty → y∈B
  joins : ∀j∈B,JoinedIn B y j
variable (C:Slices A B)

def Slices.first : C(X,X×Y) := ⟨fun t => (t,C.y),by fun_prop⟩
def Slices.second : C(Y,X×Y) := ⟨fun t => (C.x,t),by fun_prop⟩

theorem combine [PathConnectedSpace X] [PathConnectedSpace Y] (h:Cocycle (pair (A×ˢB)) u)
    (a:∀p,Returns (pair A) p → u (row p C.y)=0) (b:∀q,Returns (pair B) q → u (col C.x q)=0) :
    ∃v,Primitive u v ∧ ∀z∈A×ˢB,v z=0 := by
  let s := fun i => (PathConnectedSpace.joined C.x i).some
  have paths (j:Y) : ∃p:Path C.y j, j∈B → ∀r,p r∈B := by
    by_cases n:j∈B
    · obtain ⟨t,k⟩ := C.joins j n;exact ⟨t,fun _ => k⟩
    exact ⟨(PathConnectedSpace.joined _ _).some,fun m => (n m).elim⟩
  choose t m using paths
  obtain ⟨f,k,i⟩ := primitive A C.x (fun v => C.left ⟨_,C.right v⟩) (h.closed.pull C.first) a
  obtain ⟨g,l,j⟩ := primitive B C.y (fun v => C.right ⟨_,C.left v⟩) (h.closed.pull C.second) b
  refine ⟨fun z => f z.1+g z.2+correction C.x C.y t u z.1 z.2,fun p => ?_,?_⟩
  · let r := ContinuousMap.fst.comp p
    let w := ContinuousMap.snd.comp p
    have d := split C.x C.y s t h.closed r w
    rw [show u (row r C.y)=_ from k r,show u (col C.x w)=_ from l w] at d
    change u (r.prodMk w)=f (r 1)+g (w 1)+correction _ _ _ _ (r 1) (w 1)-
      (f (r 0)+g (w 0)+correction _ _ _ _ (r 0) (w 0))
    rw [d];abel
  rintro ⟨x,y⟩ ⟨v,w⟩
  have e (z:X) (s:z∈A) : u (col z (t y).toContinuousMap)=0 := vanishes h (fun r => ⟨s,m y w r⟩)
  dsimp only [correction]
  rw [i x v,j y w,e x v,e C.x (C.left ⟨y,w⟩),sub_self,zero_add,zero_add]


end SharpPeriods.CurveProducts
