module

public import PeriodNearby.Lattice

@[expose] public section

/-!
# Euler factors on successive powers of the ramified parameter
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule

variable {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
  {D : EulerOp S N} {P : Submodule S N} {q : List ℚ}

/-- To work modulo the base parameter after a ramification of order
`e`, one must test the first `e` translates, even in rank one. -/
def translates (q : List ℚ) : ℕ → List ℚ
  | 0 => []
  | e+1 => translates q e ++ q.map (· + (e:ℚ))

theorem translated (h : D.Tame P q) (e : ℕ) {x : N} (hx : x ∈ P) :
    D.run (translates q e) x ∈ lower P (D.t^e) := by
  induction e with
  | zero => exact ⟨x,hx,by change D.t^0 • x = x; simp⟩
  | succ e ih =>
    rw [translates,EulerOp.run_append]
    have he := (tame_shift h e).factors ih
    have hz : lower (lower P (D.t^e)) D.t = lower P (D.t^(e+1)) := by
      simpa only [pow_one] using lower_pow P D.t e 1
    rwa [hz] at he

theorem step_constant (E : EulerOp S N) (a b : ℚ) (x : N) :
    E.step b (E.constants a • x) = E.constants a • E.step b x := by
  rw [EulerOp.apply_step,E.linear,smul_comm (E.constants b),← smul_sub,EulerOp.apply_step]

theorem run_constant (E : EulerOp S N) (q : List ℚ) (a : ℚ) (x : N) :
    E.run q (E.constants a • x) = E.constants a • E.run q x := by
  induction q generalizing x with
  | nil => rfl
  | cons b q ih =>
    rw [EulerOp.run,AddMonoidHom.comp_apply,step_constant,ih,AddMonoidHom.comp_apply]

end SharpPeriods.Nearby
