module

public import PeriodNearby.Translates

@[expose] public section

/-!
# Euler exponents under a ramified change of parameter
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
  [IsScalarTower R S N]

/-- A solution of the comparison equation for the two transverse
Euler operators. The scale is the reciprocal ramification index. -/
structure Ramified (E : EulerOp R M) (D : EulerOp S N) (f : M →ₗ[R] N) (e : ℕ) : Prop where
  positive : 0 < e
  parameter : ∃ u : Sˣ, algebraMap R S E.t = (u : S) * D.t^e
  op : ∀ x, f (E.op x) = D.constants (e:ℚ)⁻¹ • D.op (f x)

namespace Ramified

variable {E : EulerOp R M} {D : EulerOp S N} {f : M →ₗ[R] N} {e : ℕ}
  (h : Ramified E D f e)

omit [Module R N] [IsScalarTower R S N] in
theorem scalar (b : ℚ) : algebraMap R S (E.constants b) = D.constants b := by
  exact DFunLike.congr_fun (Subsingleton.elim ((algebraMap R S).comp E.constants) D.constants) b

include h

theorem step (b : ℚ) (x : M) :
    f (E.step (b/e) x) = D.constants (e:ℚ)⁻¹ • D.step b (f x) := by
  rw [EulerOp.apply_step,EulerOp.apply_step,map_sub,h.op,map_smul,
    ← IsScalarTower.algebraMap_smul S (E.constants _) _,scalar (D := D),
    div_eq_inv_mul,map_mul,smul_sub,mul_smul]

theorem run (q : List ℚ) (x : M) :
    f (E.run (q.map (· / (e:ℚ))) x) = D.constants ((e:ℚ)⁻¹ ^ q.length) • D.run q (f x) := by
  induction q generalizing x with
  | nil => simp [EulerOp.run]
  | cons b q ih =>
    rw [List.map_cons,EulerOp.run,AddMonoidHom.comp_apply,ih,h.step,run_constant,smul_smul,
      ← map_mul,← pow_succ,EulerOp.run,AddMonoidHom.comp_apply,List.length_cons]

theorem full {P : Submodule S N} (hp : Full D.t P) :
    Full E.t ((P.restrictScalars R).comap f) := by
  obtain ⟨u,hu⟩ := h.parameter
  intro x
  obtain ⟨n,hn⟩ := hp (f x)
  refine ⟨n,?_⟩
  change f (E.t ^ n • x) ∈ P
  rw [map_smul,← IsScalarTower.algebraMap_smul S,map_pow,hu,mul_pow,← pow_mul,mul_smul]
  exact P.smul_mem _ (increase hn (Nat.le_mul_of_pos_left n h.positive))

end Ramified

end SharpPeriods.Nearby
