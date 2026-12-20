module

public import PeriodCurveProducts.Square

@[expose] public section

/-!
# Relative primitives on each slice
-/

noncomputable section

namespace SharpPeriods.CurveProducts

open Set Function CategoryTheory
open PathCocycles (Arc Closed Primitive)
open PathHomology (Returns Cocycle marked)
open Cycles.Transport (pair)
open scoped Classical Topology
set_option autoImplicit false

variable {X G:Type} [TopologicalSpace X] [AddCommGroup G]
  {u:Arc X → G} (A:Set X) (x:X)

theorem mark : marked (pair A)=A := Subtype.range_coe

theorem primitive [PathConnectedSpace X] (e:A.Nonempty → x∈A) (q:Closed u)
    (s:∀p,Returns (pair A) p → u p=0) :
    ∃f,Primitive u f ∧ ∀y∈A,f y=0 := by
  let g (y:X) := (PathConnectedSpace.joined x y).some
  refine ⟨fun y => u (g y).toContinuousMap,fun p => ?_,fun y h => ?_⟩
  · let c : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
    let d := ((g (p 0)).trans c).trans (g (p 1)).symm
    have t := s d.toContinuousMap (.inl (d.target.trans d.source.symm))
    rw [show d=((g _).trans c).trans (g _).symm from rfl,q.trans,q.trans,q.reverse] at t
    exact eq_sub_of_add_eq' (sub_eq_zero.mp (show u (g (p 0)).toContinuousMap+u p-u (g (p 1)).toContinuousMap=0 by simpa [c,sub_eq_add_neg] using t))
  apply s
  right
  rw [mark]
  exact ⟨(g y).source.symm ▸ e ⟨y,h⟩,(g y).target.symm ▸ h⟩

theorem vanishes {A:Set X} (t:Cocycle (pair A) u) {a:Arc X} (m:∀i,a i∈A) : u a=0 :=
  t.relative ⟨fun i => ⟨a i,m i⟩,a.continuous.subtype_mk _⟩


end SharpPeriods.CurveProducts
