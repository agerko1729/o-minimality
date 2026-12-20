module

public import PeriodSchmidNorm.Metric

@[expose] public section

/-! # The real part of the Hermitian pairing and its adjoint identities. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

abbrev Vec (r : ℕ) := Fin r → ℂ
variable (M H : Mat r) (x y w : Vec r) (c : ℝ)
def P (M : Mat r) (x y : Vec r) := (star x ⬝ᵥ M *ᵥ y).re

theorem right : P (H*M) x y = P H x (M *ᵥ y) := by unfold P; rw [mulVec_mulVec]
theorem left : P (Mᴴ*H) x y = P H (M *ᵥ x) y := by
  unfold P
  rw [←mulVec_mulVec,dotProduct_mulVec,star_mulVec]

theorem twist : P (Mᴴ * H * M) x y = P H (M *ᵥ x) (M *ᵥ y) := by rw [right,left]

theorem symmetric (h : H.IsHermitian) : P H x y = P H y x := by
  unfold P
  rw [star_dotProduct,Complex.star_def,conj_re,star_mulVec,h.eq,←dotProduct_mulVec]

theorem slide {M H : Mat r} (h : Adjoint H M M) (u v : Vec r) :
    P H u (M *ᵥ v) = P H (M *ᵥ u) v := by rw [←right,←h,left]

theorem plus : P (M+H) x y = P M x y + P H x y := by simp [P,add_mulVec]
theorem minus : P (M-H) x y = P M x y - P H x y := by simp [P,sub_mulVec]
theorem add₁ : P H (x+y) w = P H x w + P H y w := by simp [P]
theorem add₂ : P H x (y+w) = P H x y + P H x w := by simp [P,mulVec_add]
theorem sub₁ : P H (x-y) w = P H x w - P H y w := by simp [P]
theorem sub₂ : P H x (y-w) = P H x y - P H x w := by simp [P,mulVec_sub]
theorem scale₁ : P H (c • x) y = c * P H x y := by simp [P,star_smul,smul_dotProduct]
theorem scale₂ : P H x (c • y) = c * P H x y := by simp [P,mulVec_smul,dotProduct_smul]
theorem zero₁ : P H 0 y = 0 := by simp [P]
theorem zero₂ : P H x 0 = 0 := by simp [P]
theorem positive (h : H.PosDef) (hx : x≠0) : 0 < P H x x :=
  (RCLike.pos_iff.mp (h.dotProduct_mulVec_pos hx)).1
theorem nonneg (h : H.PosDef) : 0 ≤ P H x x := by
  by_cases e : x=0
  · rw [e,zero₁]
  exact (positive H x h e).le

def read (x y : Vec r) : Mat r →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
  toFun := fun M => P M x y
  map_add' := fun M H => plus M H x y
  map_smul' := fun _ _ => by simp [P,smul_mulVec,dotProduct_smul] }

theorem trace_eq : (Grading.outer x * H).trace.re = P H x x := by
  rw [Grading.outer,trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem length {U} (F : Grading U r) (z : ℂ) : F.lengthSq x z = P (F.H z) x x :=
  trace_eq _ _
end SharpPeriods.SchmidNorm
