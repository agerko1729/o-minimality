module

public import PeriodSchmidNorm.Metric

@[expose] public section

/-! # Second derivative rules for the real Laplacian with matrix coefficients. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f g : ℂ → E} {z : ℂ}

theorem near (h : Smooth f z) : ∀ᶠ w in 𝓝 z,DifferentiableAt ℝ f w :=
  ((h.of_le (m:=1) (by simp)).eventually (by simp)).mono fun _ t => t.differentiableAt one_ne_zero

theorem lap_map (L : E →L[ℝ] V) (h : Smooth f z) :
    lap (fun w => L (f w)) z = L (lap f z) := by
  have t (v) : D v (D v (fun w => L (f w))) z = L (D v (D v f) z) := by
    have a : D v (fun w => L (f w)) =ᶠ[𝓝 z] fun w => L (D v f w) :=
      (near h).mono (fun _ u => d_map v L u)
    rw [d_congr v a,d_map v L (h.d v).diff]
  rw [lap,lap,t,t,map_add]

theorem lap_add (h : Smooth f z) (k : Smooth g z) :
    lap (fun w => f w + g w) z = lap f z + lap g z := by
  have t (v) : D v (D v (fun w => f w + g w)) z = D v (D v f) z + D v (D v g) z := by
    have a : D v (fun w => f w + g w) =ᶠ[𝓝 z] fun w => D v f w + D v g w :=
      ((near h).and (near k)).mono fun _ b => d_add v b.1 b.2
    rw [d_congr v a,d_add v (h.d v).diff (k.d v).diff]
  rw [lap,lap,lap,t,t]
  exact add_add_add_comm ..

theorem lap_const (c : E) : lap (fun _ => c) z = 0 := by
  have e (v) : D v (fun _ => c) = fun _ => 0 := funext (d_const v c)
  rw [lap,e,e,d_const,d_const,add_zero]

theorem sum_calc (k : ℕ) (u : ℕ → ℂ → E) (h : ∀i,i<k → Smooth (u i) z) :
    let v := fun w => ∑i∈Finset.range k,u i w
    Smooth v z ∧ (∀b,D b v z = ∑i∈Finset.range k,D b (u i) z) ∧
      lap v z = ∑i∈Finset.range k,lap (u i) z := by
  induction k with
  | zero => exact ⟨contDiffAt_const,fun b => d_const b _ _,lap_const _⟩
  | succ k ih =>
    obtain ⟨t,e,f⟩ := ih (fun i g => h i (by omega))
    have a := h k (by omega)
    simp only [Finset.sum_range_succ]
    exact ⟨t.add a,fun b => by rw [d_add _ t.diff a.diff,e],by rw [lap_add t a,f]⟩
end

section
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] {f g : ℂ → E} {z : ℂ}

theorem lap_mul (h : Smooth f z) (k : Smooth g z) :
    lap (fun w => f w * g w) z = (lap f z) * g z + f z * lap g z +
      (D 1 f z * D 1 g z + D I f z * D I g z) + (D 1 f z * D 1 g z + D I f z * D I g z) := by
  have t (v) : D v (D v (fun w => f w * g w)) z =
      (f z * D v (D v g) z + D v f z * D v g z) +
      (D v f z * D v g z + D v (D v f) z * g z) := by
    have a : D v (fun w => f w * g w) =ᶠ[𝓝 z] fun w => f w * D v g w + D v f w * g w :=
      ((near h).and (near k)).mono fun _ b => d_mul v b.1 b.2
    rw [d_congr v a,d_add v (Smooth.diff (h.mul (k.d v))) (Smooth.diff ((h.d v).mul k)),
      d_mul v h.diff (k.d v).diff,d_mul v (h.d v).diff k.diff]
  simp only [lap,t,mul_add,add_mul]
  abel

theorem lap_scale (c : E) (h : Smooth f z) : lap (fun w => c * f w) z = c * lap f z := by
  rw [lap_mul contDiffAt_const h]
  simp only [lap_const,d_const,zero_mul,zero_add,add_zero]
end
end SharpPeriods.SchmidNorm
