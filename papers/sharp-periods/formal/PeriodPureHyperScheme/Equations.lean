module

public import PeriodPureHyperScheme.Coordinates

@[expose] public section

/-! # Homogeneous equations and the two-pivot cover -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureHyperScheme
open Koszul Schemes PureCurve PureDouble PureHyperelliptic LaurentPolynomial
variable {g : ℕ} (H : Data g)

theorem bound : H.f.natDegree ≤ order g := by
  have h : incl H.f = T (order g:ℤ) * reverse H.f := by
    rw [←H.reciprocal,←T_add,←mul_assoc,←T_add,show (order g:ℤ) +
      (-((g:ℤ)+1) + -((g:ℤ)+1)) = 0 by unfold order;omega,T_zero,one_mul]
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [←left_at,h,right,ite_eq_right (by omega)]

abbrev ev := PureCone.ev (q H)
theorem eval (j) : ev H (p H j) = q H j := PureCone.evaluate _ _
theorem deg (j) : p H j ∈ grading H 1 := PureCone.homogeneous _ _
theorem deg₂ (a b) : p H a * p H b ∈ grading H 2 := SetLike.mul_mem_graded (deg H a) (deg H b)

abbrev x (n) := p H (i g (min n (g+1)) (min_le_right ..))
abbrev y := p H (M g)

theorem x_eq (n) (h : n ≤ g+1) : x H n = p H (i g n h) := by simp only [x,min_eq_left h]
theorem x_val (n) (h : n ≤ g+1) : ev H (x H n) = τ H n := by rw [x_eq H n h,eval,qi]

theorem conic (n) (h : n < g) : x H (n+1) * x H (n+1) = x H n * x H (n+2) := by
  refine PureCone.ext _ (deg₂ H _ _) (deg₂ H _ _) ?_
  change ev H (x H (n+1) * x H (n+1)) = ev H (x H n * x H (n+2))
  rw [map_mul,map_mul,x_val H _ (by omega),x_val H _ (by omega),x_val H _ (by omega),←τ_add,←τ_add]
  congr 1;omega

def term (n : ℕ) := H.f.coeff n • (x H n * x H (n-(g+1)))

theorem term_val (n) (h : n ≤ order g) : ev H (term H n) =
    c (incl H.f) (incl (Polynomial.C (H.f.coeff n) * Polynomial.X^n)) := by
  have a : n-(g+1) ≤ g+1 := by unfold order at h;omega
  have b : ev H (x H n) = τ H (↑(min n (g+1))) := (eval H _).trans (qi ..)
  rw [term,map_smul,map_mul,b,x_val H _ a,←τ_add,show (↑(min n (g+1)):ℤ) + ↑(n-(g+1)) = n by omega]
  rw [←Polynomial.algebraMap_eq,←Algebra.smul_def,map_smul,map_smul,map_pow,incl_X,T_pow,mul_one]

theorem branch : y H * y H = ∑ n ∈ Finset.range (order g+1),term H n := by
  have a : (∑ n ∈ Finset.range (order g+1),term H n) ∈ grading H 2 :=
    Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (deg₂ H _ _)
  refine PureCone.ext _ (deg₂ H _ _) a ?_
  change ev H (y H * y H) = _
  rw [map_mul,show ev H (y H) = ψ H from (eval H _).trans (qm H),PureDouble.square,map_sum]
  have h := congrArg ((c (incl H.f)).comp incl)
    (Polynomial.as_sum_range_C_mul_X_pow' H.f (Nat.lt_succ_of_le (bound H)))
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun n hn => ?_)
  exact (term_val H n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))).symm


theorem irrelevant (I : Ideal (PureCone.Ring (q H))) (h : I.IsPrime)
    (a : p H (W g) ∈ I) (b : p H (E g) ∈ I) (j : Index g) : p H j ∈ I := by
  have m (n : ℕ) : x H n ∈ I := by
    induction n with
    | zero => rw [x_eq H 0 (by omega)]; exact a
    | succ n t =>
      by_cases v : n<g
      · have e : x H (n+1) * x H (n+1) ∈ I := by rw [conic H n v];exact I.mul_mem_right _ t
        exact (h.mem_or_mem e).elim id id
      simpa only [x,min_eq_right (show g+1 ≤ n+1 by omega),E] using b
  rcases cases j with ⟨n,t,rfl⟩ | rfl
  · rw [←x_eq];exact m _
  have z : y H * y H ∈ I := by
    rw [branch]
    refine I.sum_mem fun n _ => ?_
    unfold term
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ (I.mul_mem_right _ (m n))
  exact (h.mem_or_mem z).elim id id

theorem covered : PureProj.Covered (grading H) (p H) (W g) (E g) := by
  have e := SmoothProj.original_cover (p H) (grading H) (deg H) (PureCone.onto (q H))
  intro z
  have hz : z ∈ ⨆ j, AlgebraicGeometry.Proj.basicOpen (grading H) (p H j) := by rw [e];trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  rw [AlgebraicGeometry.Proj.mem_basicOpen] at hj
  rw [AlgebraicGeometry.Proj.mem_basicOpen,AlgebraicGeometry.Proj.mem_basicOpen]
  by_contra! u
  exact hj (irrelevant H z.asHomogeneousIdeal.toIdeal z.isPrime u.1 u.2 j)

end SharpPeriods.PureHyperScheme
