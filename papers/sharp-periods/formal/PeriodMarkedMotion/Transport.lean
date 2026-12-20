module

public import PeriodMarkedMotion.Path

@[expose] public section

/-!
# Actual singular cohomology transport is translation by logarithmic periods
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

namespace Family
variable (F : Family S n m)
open PathCocycles (Arc dlog Logs)
open RelativeBetti.Monodromy (entry)
open unitInterval
variable {x y : S} (γ : Path x y)
def period (i : Fin n) (j : Fin m) := dlog (F.ratio i j) γ.toContinuousMap

def pathLog (i : Fin n) (s : I) (j : Fin m) := F.logs γ i j.succ s-F.logs γ i 0 s

theorem path_exp (i : Fin n) (j : Fin m) :
    Logs ((F.ratio i j).comp γ.toContinuousMap) (F.logs γ i j.succ-F.logs γ i 0) := by
  intro t
  change Complex.exp (F.logs γ i j.succ t-F.logs γ i 0 t)=_
  rw [Complex.exp_sub,F.exp γ i j.succ,F.exp γ i 0]
  rfl

theorem increment (i : Fin n) : F.period γ i=F.pathLog γ i 1-F.pathLog γ i 0 :=
  funext fun j => (F.path_exp γ i j).increment_eq

variable (s : I) {z : S} (h : γ s=z)

theorem shift_along (w : Fin m → ℂ) :
    F.along γ s h (shift F x w)=shift F z w := by
  simp only [shift,map_sum,map_smul,constant]

theorem pull_log (i : Fin n) :
    pull 1 (entry F.space γ s h) (F.lift γ i).cls=omega (F.distinct z) i-shift F z (F.pathLog γ i s) :=
  (F.lift γ i).pull _ (F.includes γ s h)

theorem horizontal (i : Fin n) :
    F.along γ s h (omega (F.distinct x) i-shift F x (F.pathLog γ i 0))=
      omega (F.distinct z) i-shift F z (F.pathLog γ i s) :=
  (congrArg (F.along γ s h) (F.pull_log γ 0 γ.source i).symm).trans
    ((F.route γ s h _).trans (F.pull_log γ s h i))

/-- Cohomology is transported by the inverse dual of the action on
cycles. The minus sign here is essential. -/
theorem transport (i : Fin n) :
    F.move γ (omega (F.distinct x) i)=omega (F.distinct y) i-shift F y (F.period γ i) := by
  have e := F.horizontal γ 1 γ.target i
  rw [map_sub,shift_along] at e
  rw [increment,shift_sub,sub_sub_eq_add_sub]
  exact (eq_add_of_sub_eq e).trans (by abel)

theorem exponential (i : Fin n) (j : Fin m) :
    Complex.exp (F.period γ i j)=F.ratio i j y/F.ratio i j x := by
  have h := PathCocycles.increment_exp ((F.ratio i j).comp γ.toContinuousMap) (fun _ => F.ratio_ne _ _ _)
  change Complex.exp (F.period γ i j)=F.ratio i j (γ 1)/F.ratio i j (γ 0) at h
  rw [γ.source,γ.target] at h
  exact h

end Family


end SharpPeriods.MarkedMotion
