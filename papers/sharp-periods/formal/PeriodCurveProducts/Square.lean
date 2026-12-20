module

public import PeriodCurveVariation.Theorem
public import PeriodPathHomology

@[expose] public section

/-!
# Horizontal and vertical parts of a product cocycle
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
def row (p:Arc X) (y:Y) := p.prodMk (ContinuousMap.const unitInterval y)
def col (x:X) (q:Arc Y) := (ContinuousMap.const unitInterval x).prodMk q

theorem square (h:Closed u) (p:Arc X) (q:Arc Y) :
    u (row p (q 0))+u (col (p 1) q)=u (col (p 0) q)+u (row p (q 1)) :=
  h.square (p.prodMap q)

theorem diagonal (h:Closed u) (p:Arc X) (q:Arc Y) :
    u (p.prodMk q)=u (row p (q 0))+u (col (p 1) q) := by
  let a : C(unitInterval×unitInterval,X×Y) := ⟨fun t => (p t.1,q (t.1*t.2)),by fun_prop⟩
  have e₀ : PathCocycles.row a 0=row p (q 0) := ContinuousMap.ext fun t => by
    change (p t,q (t*0))=_; rw [mul_zero];rfl
  have e₁ : PathCocycles.row a 1=p.prodMk q := ContinuousMap.ext fun t => by
    change (p t,q (t*1))=_; rw [mul_one];rfl
  have b₀ : PathCocycles.col a 0=ContinuousMap.const _ (p 0,q 0) := ContinuousMap.ext fun t => by
    change (p 0,q (0*t))=_; rw [zero_mul];rfl
  have b₁ : PathCocycles.col a 1=col (p 1) q := ContinuousMap.ext fun t => by
    change (p 1,q (1*t))=_; rw [one_mul];rfl
  have s := h.square a
  rw [e₀,e₁,b₀,b₁,h.const,zero_add] at s
  exact s.symm


end SharpPeriods.CurveProducts
