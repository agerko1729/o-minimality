module

public import PeriodMarkedLine.Paths
public import PeriodPuncturePeriods.Values

@[expose] public section

/-!
# Cohomology classes of marked endpoints and logarithmic differentials
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn pole)
variable {a b} (h : Distinct a b)
open RelativeBetti (Cohomology)
open PathCocycles (dlog)

theorem compatible {G : Type} [AddCommGroup G] (h : Distinct a b) (u : Arc (Line a) → G)
    (p : PathCocycles.Closed u) : PathHomology.Cocycle (pair a b) u := by
  refine ⟨p,?_⟩
  have t : (marks a b).Finite := h.range ▸ finite_range h.mark
  let _ := t.to_subtype
  change ∀ d : Arc (marks a b),u _=0
  intro d
  have e : d=ContinuousMap.const unitInterval (d 0) :=
    ContinuousMap.ext fun _ => PreconnectedSpace.constant inferInstance d.continuous
  rw [e]
  exact p.const (d 0).val

abbrev V (a : Fin n → ℂ) (b : Fin (m+1) → ℂ) := Cohomology (pair a b) 1

/-- The relative constant with the sign giving the terminal minus
the initial value. -/
def endpoint (j : Fin m) (z : Line a) : ℂ := if z=h.mark j.succ then 1 else 0

def delta (j : Fin m) (p : Arc (Line a)) : ℂ :=
  endpoint h j (p 1) - endpoint h j (p 0)

theorem closed_delta (j : Fin m) : PathHomology.Cocycle (pair a b) (delta h j) :=
  compatible h _ (PathCocycles.Primitive.closed (v:=endpoint h j) fun _ => rfl)

include h in
theorem closed_pole (i : Fin n) : PathHomology.Cocycle (pair a b) (dlog (pole a i)) :=
  compatible h _ (PathCocycles.dlog_closed _ (PuncturePeriods.pole_ne a i))

def eta (j : Fin m) : V a b := PathHomology.period _ ℂ (closed_delta h j)
def omega (i : Fin n) : V a b := PathHomology.period _ ℂ (closed_pole h i)

theorem endpoint_eq (j : Fin m) (k : Fin (m+1)) :
    endpoint h j (h.mark k)=if k=j.succ then 1 else 0 := by
  have a' : Injective h.mark := fun _ _ e => h.marks (congrArg Subtype.val e)
  simp only [endpoint,a'.eq_iff]

theorem eta_value (j : Fin m) (p : Arc (Line a)) (e : PathHomology.Returns (pair a b) p) :
    eta h j (PathHomology.path _ ℂ p e)=delta h j p :=
  PathHomology.value _ ℂ (closed_delta h j) p e

theorem omega_value (i : Fin n) (p : Arc (Line a)) (e : PathHomology.Returns (pair a b) p) :
    omega h i (PathHomology.path _ ℂ p e)=dlog (pole a i) p :=
  PathHomology.value _ ℂ (closed_pole h i) p e


end SharpPeriods.MarkedLine
