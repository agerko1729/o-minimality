module

public import PeriodRelativeBettiMotion.Times

@[expose] public section

/-!
# Stabilization of the finite isotopy construction
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical

variable {B : Type} [MetricSpace B] (A : B × I → Config) (k : ℕ) (h : Tracks A)

theorem many {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, 1 < n*r := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  exact ⟨n,(div_lt_iff₀ hr).mp hn⟩

def size (b : B) := if ht : 0 < tick A k b then (many ht).choose else 0

theorem size_bound {b : B} (ht : 0 < tick A k b) : 1 < size A k b * tick A k b := by
  rw [size,dite_eq_left ht];exact (many ht).choose_spec

def move (p : B × I) := (finiteMove A k h (size A k p.1)).e p

theorem move_zero (b : B) : move A k h (b,0) = Equiv.refl ℂ :=
  settled A k 0 (b,0) h (by simp) (Nat.zero_le _)

theorem move_off {b : B} (ht : ¬ 0 < tick A k b) (t : I) : move A k h (b,t) = Equiv.refl ℂ := by
  rw [move,size,dite_eq_right ht];rfl

theorem move_done (p : B × I) (n : ℕ) (he : 1 < n * tick A k p.1) :
    move A k h p = (finiteMove A k h n).e p := by
  have ht : 0 < tick A k p.1 := by
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (le_of_not_gt hn))) (zero_lt_one.trans he)
  rcases le_total n (size A k p.1) with hn | hn
  · exact settled A k _ p h (p.2.2.2.trans he.le) hn
  · exact (settled A k _ p h (p.2.2.2.trans (size_bound A k ht).le) hn).symm

/-- Near a parameter with positive step size a single fixed
finite composition suffices throughout the neighborhood. -/
theorem bounded_steps {b : B} (ht : 0 < tick A k b) :
    ∃ n, ∀ᶠ c in 𝓝 b, ∀ t, move A k h (c,t) = (finiteMove A k h n).e (c,t) := by
  obtain ⟨n,hn⟩ := many ht
  have hc : Continuous (fun c => n * tick A k c) := continuous_const.mul (continuous_tick A k)
  exact ⟨n,(hc.continuousAt.eventually (lt_mem_nhds hn)).mono fun c he t => move_done A k h (c,t) n he⟩

theorem moves_set (hc : ConstantCount A) {b : B} (he : count A b = k) (t : I) :
    (A (b,0)).image (move A k h (b,t)) = A (b,t) := by
  have ht := (tick_pos A k h b).mpr ((radius_pos A k h hc b).mpr he.ge)
  have hh := finite_match A k (size A k b) (b,t) h hc he ht
  rw [atTime,time_finish _ _ _ _ (t.2.2.trans (size_bound A k ht).le)] at hh
  exact hh

end SharpPeriods.RelativeBetti.Motion
