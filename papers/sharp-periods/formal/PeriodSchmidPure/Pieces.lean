module

public import PeriodSchmidCoordinates.Theorem
public import PeriodSchmidMatrix
public import PeriodHodge.Pure

@[expose] public section

/-!
# From step projections to the orthogonal Hodge pieces
-/

noncomputable section

namespace SharpPeriods.SchmidPure

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
open Hodge (Flag upper Pure)
open SchmidScale (weight)
variable {n : ℕ} (F : Flag upper r n) {z : ℂ} (hz : z∈upper)


def component (j : ℕ) := F.P j z-F.P (j+1) z

include hz
theorem cut {i j : ℕ} (hi : i≤n+1) (hj : j≤n) :
    F.P i z*component F (z := z) j=if i≤j then component F (z := z) j else 0 := by
  unfold component
  rw [mul_sub]
  by_cases t : i≤j
  · rw [ite_eq_left t,F.nested z hz _ _ t (by omega),F.nested z hz _ _ (by omega) (by omega)]
  rw [ite_eq_right t,F.reverse hz (by omega) hi,F.reverse hz (by omega) hi,sub_self]

theorem back {i j : ℕ} (hi : i≤n+1) (hj : j≤n) :
    component F (z := z) j*F.P i z=if i≤j then component F (z := z) j else 0 := by
  rw [← cut F hz hi hj,component,mul_sub,sub_mul,F.commute hz hi (by omega),F.commute hz hi (by omega)]

def pieces : Pieces r (n+1) where
  E i := component F (z := z) i.val
  total := by
    rw [Fin.sum_univ_eq_sum_range,show (component F (z := z))=(fun i => F.P i z-F.P (i+1) z) from rfl,
      Finset.sum_range_sub' (fun i => F.P i z),F.first z hz,F.last z hz,sub_zero]
  mul i j := by
    have hi := i.isLt
    have hj := j.isLt
    rw [show component F (z := z) i.val=F.P i.val z-F.P (i.val+1) z from rfl,sub_mul,cut F hz (by omega) (by omega),cut F hz (by omega) (by omega)]
    rcases lt_trichotomy i j with t|rfl|t
    · simp [show i.val≤j.val by omega,show i.val+1≤j.val by omega,t.ne]
    · simp [component]
    simp [show ¬i.val≤j.val by omega,show ¬i.val+1≤j.val by omega,t.ne']

theorem orth (i : Fin (n+1)) : Adjoint F.Q ((pieces F hz).E i) ((pieces F hz).E i) :=
  (F.orth z hz i.val i.isLt.le).sub (F.orth z hz (i.val+1) i.isLt)

theorem operators (f : ℕ → ℝ) : F.operator f z=(pieces F hz).diagonal (fun i => f i.val) := by
  let P := pieces F hz
  have h (i : Fin (n+1)) : F.operator f z * P.E i=f i.val • P.E i := by
    have k : i.val≤n := Nat.lt_succ_iff.mp i.isLt
    refine Hodge.layers_left _ _ k (fun j s => ?_) (fun j t u => ?_)
    · exact (cut F hz (by omega) k).trans (ite_eq_left s)
    exact (cut F hz (by omega) k).trans (ite_eq_right t.not_ge)
  rw [← mul_one (F.operator f z),← P.total,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => h i)


end SharpPeriods.SchmidPure
