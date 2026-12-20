module

public import PeriodMarkedMotion.Transport

@[expose] public section

/-!
# Bases adapted to arbitrary logarithmic corrections
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

abbrev ArrayLog (n m : ℕ) := Fin n → Fin m → ℂ

theorem shift_smul (F : Family S n m) (x : S) (c : ℂ) (a : Fin m → ℂ) :
    shift F x (c • a)=c • shift F x a := by
  simp [shift,Finset.smul_sum,smul_smul]

@[simp] theorem shift_zero (F : Family S n m) (x : S) : shift F x 0=0 := by simp [shift]

namespace Family
variable (F : Family S n m)
open Module
variable (x : S) (A : ArrayLog n m)

def columns : Index n m → F.V x :=
  Sum.elim (eta (F.distinct x)) (fun i => omega (F.distinct x) i - shift F x (A i))

theorem spans : ⊤ ≤ Submodule.span ℂ (range (F.columns x A)) := by
  let U := Submodule.span ℂ (range (F.columns x A))
  have l (j) : eta (F.distinct x) j ∈ U := Submodule.subset_span ⟨.inl j,rfl⟩
  refine (spanning (F.distinct x)).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨j|i,rfl⟩
  · exact l j
  · have z : shift F x (A i) ∈ U := U.sum_mem (fun j _ => U.smul_mem _ (l j))
    have y : omega (F.distinct x) i-shift F x (A i) ∈ U :=
      Submodule.subset_span ⟨.inr i,rfl⟩
    have t := U.add_mem y z
    rw [sub_add_cancel] at t
    exact t

def frame : Basis (Index n m) ℂ (F.V x) :=
  Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank (F.spans x A)
    (finrank_eq_card_basis (basis (F.distinct x))).symm) (F.spans x A)

@[simp] theorem frame_left (j : Fin m) : F.frame x A (.inl j)=eta (F.distinct x) j := Basis.mk_apply _ _ _
@[simp] theorem frame_right (i : Fin n) :
    F.frame x A (.inr i)=omega (F.distinct x) i-shift F x (A i) := Basis.mk_apply _ _ _

variable {x} {y : S}

theorem translated (γ : Path x y) (k : Index n m) :
    F.move γ (F.frame x A k)=F.frame y (F.period γ + A) k := by
  cases k with
  | inl j => rw [frame_left,frame_left]; exact F.constant γ 1 γ.target j
  | inr i => rw [frame_right,frame_right,map_sub,transport,shift_along,Pi.add_apply,shift_add,sub_sub]

end Family


end SharpPeriods.MarkedMotion
