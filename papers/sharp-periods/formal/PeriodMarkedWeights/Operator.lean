module

public import PeriodMarkedWeights.Relative
public import PeriodAdmissibleLog

@[expose] public section

/-!
# Monodromy logarithm on the actual singular stalk
-/

noncomputable section

namespace SharpPeriods.MarkedWeights

open Set Function CategoryTheory Filter MarkedLine MarkedMotion
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) (x : S)


variable {x} (γ : Path x x)

abbrev T := (F.move γ).toLinearMap
abbrev N := shear F x (F.period γ)

theorem difference : T F γ - 1=N F γ := by
  refine (basis (F.distinct x)).ext ?_
  rintro (j|i)
  · rw [basis_apply]
    change F.move γ (eta (F.distinct x) j) - eta (F.distinct x) j=N F γ (eta (F.distinct x) j)
    rw [Family.constant,sub_self,shear_left]
  rw [basis_apply]
  change F.move γ (omega (F.distinct x) i) - omega (F.distinct x) i=N F γ (omega (F.distinct x) i)
  rw [Family.transport,shear_right]
  abel

theorem unipotent : (T F γ-1)^2=0 := by rw [difference,square]

theorem log_two {A : Type*} [Ring A] [Algebra ℚ A] {u : A} (h : (u-1)^2=0) :
    AdmissibleLog.normalized 2 1 u=u-1 := by
  simp [AdmissibleLog.normalized,AdmissibleLog.log,Finset.sum_range_succ,h]

theorem logarithm : AdmissibleLog.normalized 2 1 (T F γ)=N F γ :=
  (log_two (unipotent F γ)).trans (difference F γ)

theorem homogeneous (x : S) (a : ℂ) (z : ArrayLog n m) :
    shear F x (a • z)=a • shear F x z := by
  refine (basis (F.distinct x)).ext ?_
  rintro (j|i) <;> simp [forms,shift_smul]

theorem power (d : ℕ) :
    AdmissibleLog.normalized 2 1 ((T F γ)^d)=shear F x ((d:ℂ) • F.period γ) := by
  have a : (T F γ ^ 1-1)^2=0 := by simpa using unipotent F γ
  rw [AdmissibleLog.cover a,logarithm,homogeneous]
  simp [Nat.cast_smul_eq_nsmul]


end SharpPeriods.MarkedWeights
