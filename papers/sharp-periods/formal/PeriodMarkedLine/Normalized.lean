module

public import PeriodMarkedLine.Matrix

@[expose] public section

/-!
# Integral Betti coordinates expressed by the logarithmic classes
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
def normalized (i : Fin n) : V a b :=
  turn⁻¹ • (omega h i - ∑ j,s.logs j i • eta h j)

theorem normalized_apply (i : Fin n) (x : RelativeBetti.H (pair a b) 1) :
    s.normalized i x=turn⁻¹*(omega h i x-∑ j,s.logs j i*eta h j x) := by
  simp only [normalized,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.sum_apply,smul_eq_mul]

theorem normalized_ray (i : Fin n) (j : Fin m) : s.normalized i (s.cycle ℂ (.inl j))=0 := by
  refine (s.normalized_apply i (s.cycle ℂ (.inl j))).trans ?_
  simp [omega_ray,eta_ray,mul_ite]

theorem normalized_loop (i k : Fin n) :
    s.normalized i (s.cycle ℂ (.inr k))=if i=k then 1 else 0 := by
  refine (s.normalized_apply i (s.cycle ℂ (.inr k))).trans ?_
  simp only [omega_loop,eta_loop,mul_zero,Finset.sum_const_zero,sub_zero,mul_ite,
    inv_mul_cancel₀ PuncturePeriods.turn_ne]

def dual : Index n m → V a b := Sum.elim (eta h) s.normalized

theorem kronecker (i j : Index n m) : s.dual i (s.cycle ℂ j) = if i=j then 1 else 0 := by
  cases i <;> cases j <;> simp [dual,eta_ray,eta_loop,normalized_ray,normalized_loop]

end Cuts


end SharpPeriods.MarkedLine
