module

public import PeriodCriterion.Products
public import SharpLN.RealJacobian

@[expose] public section

/-!
# From rational partial derivatives to a list with one common denominator
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation SmoothSA Set

open scoped ContDiff

variable {n k m d : ℕ}

theorem expr_prod {ι : Type} [DecidableEq ι] (s : Finset ι) {q : ι → RealSpace m → ℝ}
    (hq : ∀ i, BExpr d (q i)) : BExpr (s.card*d) (fun x => ∏ i ∈ s, q i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using BExpr.const (σ := Fin m) (d := 0) 1
  | insert i s hi ih => simpa [hi,Nat.succ_mul,add_comm] using (hq i).mul ih

/-- Separate rational expressions for the ordinary coordinate derivatives. -/
structure RationalList (n k : ℕ) where
  lo : RealSpace n
  hi : RealSpace n
  val : RealSpace n → RealSpace k
  level : ℕ
  degree : ℕ
  analytic : ∀ x ∈ Morse.box lo hi, AnalyticAt ℝ val x
  den : Fin k × Fin n → RealSpace (n+k) → ℝ
  num : Fin k × Fin n → RealSpace (n+k) → ℝ
  den_cost : ∀ l, BExpr degree (den l)
  num_cost : ∀ l, BExpr degree (num l)
  nonzero : ∀ x ∈ Morse.box lo hi, ∀ l, den l (join (x,val x)) ≠ 0
  partial_eq : ∀ x ∈ Morse.box lo hi, ∀ i j,
    Morse.jet (fun y => val y i) x j = num (i,j) (join (x,val x)) / den (i,j) (join (x,val x))

namespace RationalList

variable (A : RationalList n k)

def entry : Entry n k where
  lo := A.lo
  hi := A.hi
  val := A.val
  level := A.level
  degree := (k*n+1)*A.degree
  smooth x hx := (A.analytic x hx).contDiffAt
  den z := ∏ l, A.den l z
  num i j z := (∏ l ∈ Finset.univ.erase (i,j), A.den l z) * A.num (i,j) z
  den_cost := (expr_prod Finset.univ A.den_cost).mono (by
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _))
  num_cost i j := ((expr_prod (Finset.univ.erase (i,j)) A.den_cost).mul (A.num_cost (i,j))).mono (by
    rw [Nat.add_mul,one_mul]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod,Fintype.card_fin] using (Finset.univ.erase (i,j)).card_le_univ)
  nonzero x hx := Finset.prod_ne_zero_iff.mpr (fun l _ => A.nonzero x hx l)
  equation x hx i w := by
    rw [Morse.jet_linear]
    simp only [Morse.linear,sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
      Finset.sum_mul,A.partial_eq x hx]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (i,j))]
    field_simp [A.nonzero x hx (i,j)]

end RationalList

end SharpPeriods.Criterion
