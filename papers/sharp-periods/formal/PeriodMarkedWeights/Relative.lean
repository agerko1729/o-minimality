module

public import PeriodMarkedWeights.Shear

@[expose] public section

/-!
# The relative monodromy filtration without an invariant splitting
-/

noncomputable section

namespace SharpPeriods.MarkedWeights

open Set Function CategoryTheory Filter MarkedLine MarkedMotion
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) (x : S)


open AdmissibleGraded RelativeMonodromy
variable (A : ArrayLog n m)

theorem increases : Monotone (W F x) := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [W] at *

theorem strict : StrictMono centers := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [centers] at *

theorem trivial : Trivial (shear F x A) (W F x) := by
  intro i
  fin_cases i
  · exact fun _ hv => kills F x A hv
  exact fun v _ => lowers F x A v

theorem chain : AdmissibleWeights.Chain (shear F x A) (W F x) centers := by
  refine ⟨rfl,rfl,increases F x,strict.monotone,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => rintro v rfl;exact map_zero _
  | succ j => exact fun _ hv => increases F x (Fin.castSucc_le_succ j) (trivial F x A j hv)

theorem spacing : Spaced centers := by
  intro i j e
  fin_cases i <;> fin_cases j <;> simp [centers] at *

theorem relative : Relative (shear F x A) (W F x) centers (level (W F x) centers) :=
  (result (chain F x A) (trivial F x A)).spaced spacing

theorem unsplit (h : A≠0) : ¬ Split (shear F x A) (W F x) := by
  rintro g
  obtain ⟨p,hp,e⟩ := g 1
  apply h
  apply (zero_iff F x A).mp
  refine LinearMap.ext fun v => ?_
  have hh : shear F x A (p v)=0 := kills F x A (hp.into _)
  rw [e,hp.fixes _ (lowers F x A v)] at hh
  exact hh


end SharpPeriods.MarkedWeights
