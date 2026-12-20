module

public import PeriodMarkedWeights.Spans
public import PeriodAdmissibleGraded

@[expose] public section

/-!
# An explicit square-zero lowering operator
-/

noncomputable section

namespace SharpPeriods.MarkedWeights

open Set Function CategoryTheory Filter MarkedLine MarkedMotion
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) (x : S)


variable (A : ArrayLog n m)

def shear : Module.End ℂ (F.V x) :=
  (basis (F.distinct x)).constr ℂ (Sum.elim (fun _ => 0) (fun i => -shift F x (A i)))

@[simp] theorem shear_left (j : Fin m) : shear F x A (eta (F.distinct x) j)=0 := by
  have h := (basis (F.distinct x)).constr_basis ℂ
    (Sum.elim (fun _ => 0) (fun i => -shift F x (A i))) (.inl j)
  simpa only [shear,basis_apply,forms,Sum.elim_inl] using h

@[simp] theorem shear_right (i : Fin n) : shear F x A (omega (F.distinct x) i)= -shift F x (A i) := by
  have h := (basis (F.distinct x)).constr_basis ℂ
    (Sum.elim (fun _ => 0) (fun k => -shift F x (A k))) (.inr i)
  simpa only [shear,basis_apply,forms,Sum.elim_inr] using h

theorem kills : bottom F x ≤ (shear F x A).ker :=
  Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact shear_left F x A j)

theorem lowers (v : F.V x) : shear F x A v ∈ bottom F x := by
  have h : ⊤ ≤ (bottom F x).comap (shear F x A) :=
    (spanning (F.distinct x)).trans (Submodule.span_le.mpr (by
      rintro _ ⟨j|i,rfl⟩
      · change shear F x A (eta (F.distinct x) j) ∈ bottom F x
        rw [shear_left]
        exact Submodule.zero_mem _
      change shear F x A (omega (F.distinct x) i) ∈ bottom F x
      rw [shear_right]
      exact (bottom F x).neg_mem (shift_mem F x _)))
  exact h Submodule.mem_top

theorem square : (shear F x A)^2=0 :=
  LinearMap.ext (fun v => kills F x A (lowers F x A v))

theorem zero_iff : shear F x A=0 ↔ A=0 := by
  constructor
  · intro h
    funext i j
    have e := shear_right F x A i
    rw [h,LinearMap.zero_apply,eq_comm,neg_eq_zero] at e
    rw [← shift_ray F x (A i) (cuts (F.distinct x)) j,e]
    rfl
  rintro rfl
  refine (basis (F.distinct x)).ext ?_
  rintro (i|i) <;> simp [forms]


end SharpPeriods.MarkedWeights
