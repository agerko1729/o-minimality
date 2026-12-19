module

public import PeriodNearby.Morphisms

@[expose] public section

/-!
# Rational graded exponents on a finite interval of a nearby-cycle filtration
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule Function

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (E : EulerOp R M)

/-- A full interval of a discrete filtration. On each graded quotient
the Euler operator minus the specified rational exponent is nilpotent.
The interval ends in the shift by the local parameter. -/
structure Interval where
  levels : ℕ
  pieces : ℕ → Submodule R M
  finite : (pieces 0).FG
  full : Full E.t (pieces 0)
  stable : ∀ n, n ≤ levels → E.Stable (pieces n)
  decreasing : ∀ n, n < levels → pieces (n+1) ≤ pieces n
  shift : pieces levels ≤ lower (pieces 0) E.t
  exponent : ℕ → ℚ
  weight : ℕ → ℕ
  nilpotent : ∀ n, n < levels → Set.MapsTo ((E.step (exponent n))^[weight n]) (pieces n) (pieces (n+1))

theorem run_replicate (a : ℚ) (k : ℕ) (x : M) :
    E.run (List.replicate k a) x = (E.step a)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,EulerOp.run,AddMonoidHom.comp_apply,ih,iterate_succ_apply]

namespace Interval
variable {E} (P : Interval E)

def factors : ℕ → List ℚ
  | 0 => []
  | n+1 => factors n ++ List.replicate (P.weight n) (P.exponent n)

theorem graded (n : ℕ) (hn : n ≤ P.levels) : Set.MapsTo (E.run (P.factors n)) (P.pieces 0) (P.pieces n) := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro x hx
    rw [factors,EulerOp.run_append,run_replicate]
    exact P.nilpotent n (by omega) (ih (by omega) hx)

include P in
theorem regular : Regular E :=
  ⟨P.pieces 0,P.factors P.levels,P.finite,P.full,P.stable 0 (Nat.zero_le _),
    fun _ h => P.shift (P.graded _ le_rfl h)⟩

end Interval

end SharpPeriods.Nearby
