module

public import PeriodRelativeBettiSubmersion.Real

@[expose] public section

/-!
# Compactifying the coordinates of an affine chart continuously
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set Topology Filter Stokes.Description
open scoped Classical Topology
namespace Padding

variable {m : ℕ}

def scale (x : RealSpace m) := 1 + ∑ i, x i ^ 2
def pos (x : RealSpace m) : Option (Fin m) → ℝ
  | none => 1
  | some i => x i
def map (x : RealSpace m) (i : Option (Fin m)) := pos x i / scale x

theorem one (x : RealSpace m) : 1 ≤ scale x := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem positive (x : RealSpace m) : 0 < scale x := zero_lt_one.trans_le (one x)
theorem bound (x : RealSpace m) (i : Option (Fin m)) : pos x i ^2 ≤ scale x := by
  cases i with
  | none => simpa only [pos,one_pow] using one x
  | some i =>
    exact (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

theorem size (x : RealSpace m) (i : Option (Fin m)) : map x i ^ 2 * scale x ≤ 1 := by
  calc
    _ = pos x i ^ 2 / scale x := by unfold map;field_simp
    _ ≤ 1 := (div_le_one (positive x)).mpr (bound x i)

theorem far (i : Option (Fin m)) {r : ℝ} (hr : 0 < r) :
    ∃ K : Set (RealSpace m), IsCompact K ∧ ∀ x ∉ K, |map x i| < r := by
  let W := (r^2)⁻¹
  let K : Set (RealSpace m) := Icc (fun _ => -(W+1)) (fun _ => W+1)
  refine ⟨K,isCompact_Icc,fun x hx => by_contra fun e => hx ?_⟩
  have h1 : r^2 ≤ map x i ^2 := by nlinarith [le_of_not_gt e,sq_abs (map x i)]
  have h2 : scale x ≤ W := by
    rw [show W = 1 / r^2 by simp [W]]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h1 (positive x).le).trans (size x i)
  have proof (j : Fin m) : -(W+1) ≤ x j ∧ x j ≤ W+1 := by
    have t : x j ^2 ≤ W := (bound x (some j)).trans h2
    constructor <;> nlinarith [sq_nonneg (x j + 1),sq_nonneg (x j - 1)]
  exact ⟨fun j => (proof j).1,fun j => (proof j).2⟩

theorem cont : Continuous (map (m := m)) := by
  apply continuous_pi
  intro i
  apply Continuous.div _ (by unfold scale;fun_prop) (fun x => (positive x).ne')
  cases i <;> simp only [pos] <;> fun_prop

theorem marker (x : RealSpace m) : 0 < map x none := one_div_pos.mpr (positive x)

theorem recovers (x : RealSpace m) (i : Fin m) : map x (some i) / map x none = x i := by
  unfold map pos
  field_simp [(positive x).ne']

theorem described {n : ℕ} {x : RealSpace n → RealSpace m} {z : RealSpace n → Option (Fin m) → ℝ}
    (hx : Tuple x) (hz : Tuple z) : Described (fun t => map (x t) = z t) := by
  have hs : Poly (fun t => scale (x t)) := by
    unfold scale
    simp only [pow_two]
    exact (Stokes.Description.Poly.const 1).add (Poly.sum fun i => (hx i).mul (hx i))
  have hp (i) : Poly (fun t => pos (x t) i) := by cases i <;> first | exact Stokes.Description.Poly.const 1 | exact hx _
  refine (Described.all fun i => (hp i).eqv ((hz i).mul hs)).of_iff fun t => ?_
  exact (forall_congr' fun i => (div_eq_iff (positive _).ne').symm).trans funext_iff.symm

end Padding

end SharpPeriods.RelativeBetti.BaseChange
