module

public import PeriodCurveTest.Meromorphic
public import PeriodHodge.Gauge

@[expose] public section

/-!
# Specialization of matrix identities and invertibility on punctured discs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped Topology
open Filter Matrix Exponential

namespace DiscGerm

variable {r : ℕ} {L : Type} [Field L] (h : L →+* K)

def RepMat (A : Matrix (Fin r) (Fin r) L) (F : ℂ → Mat r) :=
  ∀ i j, Rep (h (A i j)) (fun z => F z i j)

def liftMat (A : Matrix (Fin r) (Fin r) L) (z : ℂ) : Mat r := fun i j => fn (h (A i j)) z

theorem lift_rep (A : Matrix (Fin r) (Fin r) L) : RepMat h A (liftMat h A) := fun _ _ => fn_rep _

namespace RepMat

variable {h} {A B : Matrix (Fin r) (Fin r) L} {U V : ℂ → Mat r}

theorem observe (hu : RepMat h A U) (hv : RepMat h B V) (he : A = B) : U =ᶠ[𝓝[≠] 0] V := by
  subst B
  have hm := eventually_all.mpr fun i => eventually_all.mpr fun j => (hu i j).eq (hv i j) rfl
  exact hm.mono fun _ h => Matrix.ext h

theorem one : RepMat h 1 (fun _ => (1 : Mat r)) := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · rw [map_one]; exact Rep.one
  · rw [map_zero]; exact Rep.zero

theorem add (hu : RepMat h A U) (hv : RepMat h B V) : RepMat h (A+B) (fun z => U z + V z) := by
  intro i j
  rw [Matrix.add_apply,map_add]
  exact (hu i j).add (hv i j)

theorem mul (hu : RepMat h A U) (hv : RepMat h B V) : RepMat h (A*B) (fun z => U z * V z) := by
  intro i j
  simp only [Matrix.mul_apply,map_sum,map_mul]
  exact Rep.sum _ fun k _ => (hu i k).mul (hv k j)

theorem unit (hu : RepMat h A U) (ha : IsUnit A) : ∀ᶠ z in 𝓝[≠] 0, IsUnit (U z) := by
  have he := Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det _).mp ha)
  have hh := ((lift_rep h A⁻¹).mul hu).observe one he
  filter_upwards [hh] with z hp
  change liftMat h A⁻¹ z * U z = 1 at hp
  exact isUnit_of_mul_isUnit_right (hp.symm ▸ isUnit_one)

theorem analytic (hu : RepMat h A U) : ∀ᶠ z in 𝓝[≠] 0, ∀ i j, AnalyticAt ℂ (fun t => U t i j) z :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (hu i j).meromorphic.eventually_analyticAt

end RepMat
end DiscGerm

end SharpPeriods.CurveTest
