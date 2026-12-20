module

public import PeriodCycles.Affine

@[expose] public section

/-!
# Periods of the edges of a singular triangle
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


abbrev Arc (X : Type) [TopologicalSpace X] := C(I,X)
abbrev param : C(I,Delta 1) := StdSimplex.homeomorphI.symm
abbrev time : C(Delta 1,I) := StdSimplex.homeomorphI

@[simp] theorem time_param (t : I) : time (param t)=t := StdSimplex.homeomorphI.apply_symm_apply t
@[simp] theorem param_time (x : Delta 1) : param (time x)=x := StdSimplex.homeomorphI.symm_apply_apply x

@[simp] theorem origin : param 0=StdSimplex.single 0 :=
  StdSimplex.homeomorphI.injective (by simp [param])
@[simp] theorem finish : param 1=StdSimplex.single 1 :=
  StdSimplex.homeomorphI.injective (by simp [param])

def side (a : Simp X 2) (i : Fin 3) : Arc X := (face a i).comp param

@[simp] theorem side_zero (a : Simp X 2) (i : Fin 3) :
    side a i 0=a (.single (i.succAbove 0)) := by simp [side,face]
@[simp] theorem side_one (a : Simp X 2) (i : Fin 3) :
    side a i 1=a (.single (i.succAbove 1)) := by simp [side,face]

/-- Additivity on continuous singular triangles. No continuity of the
function on path space is required. -/
def Closed (u : Arc X → G) := ∀ a : Simp X 2,u (side a 2)+u (side a 0)=u (side a 1)
def Primitive (u : Arc X → G) (v : X → G) := ∀ a : Arc X,u a=v (a 1)-v (a 0)

theorem Primitive.closed {u : Arc X → G} {v : X → G} (h : Primitive u v) : Closed u := by
  intro a
  rw [h,h,h]
  simp only [side_zero,side_one]
  change v (a (.single 1))-v (a (.single 0))+(v (a (.single 2))-v (a (.single 1)))=
    v (a (.single 2))-v (a (.single 0))
  abel

theorem Closed.pull {u : Arc X → G} (h : Closed u) (f : C(Y,X)) :
    Closed (fun a => u (f.comp a)) := fun a => h (f.comp a)

theorem Closed.const {u : Arc X → G} (h : Closed u) (x : X) :
    u (.const I x)=0 := by
  have e := h (.const (Delta 2) x)
  change u (.const I x)+u (.const I x)=u (.const I x) at e
  exact add_eq_left.mp e


end SharpPeriods.PathCocycles
