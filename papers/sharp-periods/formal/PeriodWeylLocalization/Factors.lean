module

public import PeriodWeylLocalization.Inverse
public import PeriodWeylLocalization.Quotient

@[expose] public section

/-!
# The falling factorials in the residue along yf = 1
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
open MvPolynomial
variable (f : Poly K n)

variable (K) in
def falling (j : ℕ) : ℕ → K
  | 0 => 1
  | k+1 => (j-k : K) * falling j k

theorem raising (j k : ℕ) : falling K (j+1) (k+1) = (j+1 : K) * falling K j k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    rw [falling,ih,falling,Nat.cast_add_one,Nat.cast_add_one]
    ring

theorem difference (j k : ℕ) : falling K (j+1) k = falling K j k + k * falling K j (k-1) := by
  cases k with
  | zero => simp [falling]
  | succ k =>
    rw [raising,falling,Nat.add_sub_cancel,Nat.cast_add_one]
    ring

abbrev Space := Quotient.Out (source P f)
def localized : Weyl K n (Space P f) := Quotient.output (source P f)
abbrev project := Quotient.π (source P f)
def term (j k : ℕ) := (project P f).comp (mon K j k)
def stage (j : ℕ) := term P f j 0

theorem criterion (h : Criterion P) : Criterion (localized P f) :=
  Quotient.criterion _ (source_criterion P f h)

theorem rule_z (j k : ℕ) (v : M) :
    term P f (j+1) k (pos P f v) = term P f j k v + (k : K) • term P f j (k-1) v := by
  have h := Quotient.z (source P f) (mon K j k v)
  rw [z,map_add,map_smul,map_sub,neg_smul] at h
  exact sub_eq_iff_eq_add'.mp (neg_add_eq_zero.mp h).symm

theorem rule_y (j k : ℕ) (v : M) :
    term P f (j+1) (k+1) (pos P f v) = (j+1 : K) • term P f j k v := by
  have h := Quotient.dy (source P f) (mon K (j+1) k v)
  rw [dy,map_sub,map_smul,Nat.cast_add_one,Nat.add_sub_cancel] at h
  exact (sub_eq_zero.mp h).symm

theorem transition (j : ℕ) (v : M) : stage P f (j+1) (pos P f v) = stage P f j v := by
  simpa [stage] using rule_z P f j 0 v

/-- After eliminating the two extra variables, every monomial
reduces to a single fraction with denominator f^(j+1). -/
theorem reduction (j k : ℕ) (v : M) :
    term P f j k v = falling K j k • stage P f j v := by
  induction k with
  | zero => simp [stage,falling]
  | succ k ih =>
    have e := (rule_z P f j (k+1) v).symm.trans (rule_y P f j k v)
    rw [Nat.add_sub_cancel,Nat.cast_add_one] at e
    rw [eq_sub_of_add_eq e,← sub_smul,ih,smul_smul,falling]
    congr 2
    ring

end SharpPeriods.WeylLocalization
