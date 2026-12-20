module

public import PeriodMarkedLine.Normalized
public import PeriodMarkedLine.Generation

@[expose] public section

/-!
# Integral and complex bases of the original relative homology
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)

open PathCocycles (Arc)
open PuncturePeriods (Radius turn pole)
variable {a b} (h : Distinct a b)
namespace Cuts
variable {h} (s : Cuts h)
open Module

abbrev complex : Index n m → RelativeBetti.H (pair a b) 1 := s.cycle ℂ
abbrev integral : Index n m → RelativeBetti.HZ (pair a b) 1 := s.cycle ℤ

theorem independent : LinearIndependent ℂ s.complex := by
  apply Fintype.linearIndependent_iff.mpr
  intro g e i
  have p := congrArg (s.dual i) e
  have u (j : Index n m) : s.dual i (s.complex j)=if i=j then 1 else 0 := s.kronecker _ _
  simp only [map_sum,map_smul,smul_eq_mul,map_zero,u,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true] at p
  exact p

theorem independentZ : LinearIndependent ℤ s.integral := by
  apply Fintype.linearIndependent_iff.mpr
  intro g e i
  let f := RelativeBetti.inc (pair a b) 1
  have u (j : Index n m) : f (g j • s.integral j)=(g j:ℂ) • s.complex j := by
    rw [Int.cast_smul_eq_zsmul ℂ,map_zsmul]
    exact congrArg (g j • ·) (s.integer j)
  have p := congrArg f e
  simp only [map_sum,map_zero] at p
  have d : ∑ j, (g j:ℂ) • s.complex j=0 := by
    refine Eq.trans ?_ p
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (u j).symm.trans (congrArg f ?_)
    simpa only [Int.cast_id] using (Int.cast_smul_eq_zsmul ℤ (g j) (s.integral j)).symm
  exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp s.independent (fun j => (g j:ℂ)) d i)

def betti : Basis (Index n m) ℂ (RelativeBetti.H (pair a b) 1) := .mk s.independent (s.spans ℂ).ge
def integers : Basis (Index n m) ℤ (RelativeBetti.HZ (pair a b) 1) := .mk s.independentZ (s.spans ℤ).ge

theorem betti_apply (i : Index n m) : s.betti i=s.cycle ℂ i := Basis.mk_apply _ _ _
theorem integers_apply (i : Index n m) : s.integers i=s.cycle ℤ i := Basis.mk_apply _ _ _

theorem inc (i : Index n m) : RelativeBetti.inc (pair a b) 1 (s.integers i)=s.betti i := by
  rw [integers_apply,betti_apply,integer]

theorem dual_eq (i : Index n m) : s.betti.dualBasis i=s.dual i := by
  apply s.betti.ext
  intro j
  rw [Basis.dualBasis_apply_self,betti_apply,kronecker]
  simp only [eq_comm]

end Cuts


end SharpPeriods.MarkedLine
