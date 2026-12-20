module

public import PeriodWeylExtension.Model

@[expose] public section

/-!
# The normal coordinate is locally nilpotent
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylExtension

open SpecializationCenter AlgebraicBundleGrowth

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
variable (delta : Bool)

def sign (K : Type) [Field K] := if delta then (-1 : K) else 1

theorem normal_single (j : ℕ) (v : M) :
    (extend P delta).action (normal delta) (single j v) =
      (sign delta K * (j : K)) • single (j-1) v := by
  cases delta <;> simp [extend,normal,sign,Weyl.action,firstD,firstX,neg_smul]

theorem locally_nil (j : ℕ) (v : M) (p : ℕ) (hp : j < p) :
    ((extend P delta).action (normal delta) ^ p) (single j v) = 0 := by
  induction p generalizing j with
  | zero => omega
  | succ p ih =>
    rw [pow_succ,Module.End.mul_apply,normal_single,map_smul]
    cases j with
    | zero => simp
    | succ j => rw [ih _ (by omega),smul_zero]

theorem vanishes_normal : Vanishes (extend P delta) (.X (normal delta)) := by
  refine suffices_single delta fun j v => divides_zero ?_
  filter_upwards [eventually_gt_atTop j] with p hp
  exact locally_nil P delta j v p hp

end SharpPeriods.WeylExtension
