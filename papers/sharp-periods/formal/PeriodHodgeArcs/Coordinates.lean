module

public import PeriodHodgeArcs.Primitive

@[expose] public section

/-!
# Recovering the value of every regular function from the primitive element
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeArcs

open HodgeCurves RationalEtale RationalFunctions
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  (T : Table t) (γ : ℂ → V n)

variable (a b : R)

def coordinates (z : ℂ) (i : Fin T.m) :=
  (changeBasis T γ a z).cramer (vector T γ b z) i / (changeBasis T γ a z).det

theorem rational_coordinates (h : Curve T γ) (i : Fin T.m) :
    Sphere (fun z => coordinates T γ a b z i) := by
  have d : Sphere (fun z => (changeBasis T γ a z).det) := det_sphere (fun _ _ => h.sphere _ _)
  have u : Sphere (fun z => (changeBasis T γ a z).cramer (vector T γ b z) i) := by
    simp only [Matrix.cramer_apply]
    refine det_sphere fun j k => ?_
    simp only [Matrix.updateCol_apply]
    split <;> exact h.sphere _ _
  exact ⟨fun z => (u.1 z).div (d.1 z),u.2.div d.2⟩

variable {z : ℂ} (hz : γ z ∈ principal T.H) (hd : (changeBasis T γ a z).det ≠ 0)
include hd

theorem cramer : (changeBasis T γ a z).mulVec (coordinates T γ a b z) = vector T γ b z := by
  let A := changeBasis T γ a z
  have e : coordinates T γ a b z = A.det⁻¹ • A.cramer (vector T γ b z) :=
    funext fun i => div_eq_inv_mul _ _
  rw [e,Matrix.mulVec_smul,Matrix.mulVec_cramer,← mul_smul,inv_mul_cancel₀ hd,one_smul]

include hz

theorem evaluation {x : Pt R} (hx : coords t x = γ z) :
    x b = ∑ i,coordinates T γ a b z i * x a ^ i.val := by
  have e (i) : ∑ j,vector T γ (a^j.val) z i * coordinates T γ a b z j = vector T γ b z i :=
    congrFun (cramer T γ a b hd) i
  have u (j : Fin T.m) : x a ^ j.val = ∑ i,vector T γ (a^j.val) z i * x (T.b i) :=
    (map_pow x a j.val).symm.trans (T.represents (fun y => y (a^j.val)) hz x hx).symm
  simp only [u,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have v (i) : ∑ j,coordinates T γ a b z j * vector T γ (a^j.val) z i = vector T γ b z i := by
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm ..
  simp only [v]
  exact (T.represents (fun y => y b) hz x hx).symm

end SharpPeriods.HodgeArcs
