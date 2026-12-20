module

public import PeriodCurveProducts.Primitives

@[expose] public section

/-!
# The difference from the two slices is a coboundary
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
variable (x:X) (y:Y) (s:∀i,Path x i) (t:∀j,Path y j)
def correction (u:Arc (X×Y) → G) (i:X) (j:Y) :=
  u (col i (t j).toContinuousMap)-u (col x (t j).toContinuousMap)

theorem alternative (h:Closed u) (i:X) (j:Y) :
    correction x y t u i j=u (row (s i).toContinuousMap j)-u (row (s i).toContinuousMap y) := by
  have a := square h (s i).toContinuousMap (t j).toContinuousMap
  change u (row _ (t j 0))+u (col (s i 1) _)=u (col (s i 0) _)+u (row _ (t j 1)) at a
  simp only [Path.target,Path.source] at a
  unfold correction
  rw [sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using a

include s in
theorem split (h:Closed u) (p:Arc X) (q:Arc Y) :
    u (p.prodMk q)=u (row p y)+u (col x q)+correction x y t u (p 1) (q 1)-correction x y t u (p 0) (q 0) := by
  let C := correction x y t u
  have a : u (row p (q 0))=u (row p y)+C (p 1) (q 0)-C (p 0) (q 0) := by
    have a := square h p (t (q 0)).toContinuousMap
    change u (row _ (t _ 0))+_= _ + u (row _ (t _ 1)) at a
    simp only [Path.source,Path.target] at a
    dsimp only [C,correction]
    rw [eq_sub_of_add_eq' a.symm]
    abel
  have b : u (col (p 1) q)=u (col x q)+C (p 1) (q 1)-C (p 1) (q 0) := by
    have b := square h (s (p 1)).toContinuousMap q
    change _+u (col (s _ 1) _)=u (col (s _ 0) _)+_ at b
    simp only [Path.source,Path.target] at b
    unfold C
    rw [alternative x y s t h,alternative x y s t h,eq_sub_of_add_eq' b]
    abel
  rw [diagonal h,a,b];unfold C;abel

end SharpPeriods.CurveProducts
