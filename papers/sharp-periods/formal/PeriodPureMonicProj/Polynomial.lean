module

public import PeriodPureMonicProj.Reduction

@[expose] public section

/-! # Homogeneous representatives for all polynomial coefficients of bounded degree -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)

abbrev ev := PureCone.ev (q H)
theorem eval (j) : ev H (p H j) = q H j := PureCone.evaluate _ _
theorem deg (j) : p H j ∈ grading H 1 := PureCone.homogeneous _ _
theorem deg₂ (a b) : p H a * p H b ∈ grading H 2 := SetLike.mul_mem_graded (deg H a) (deg H b)

abbrev x (n) := p H (i d (min n d) (min_le_right ..))
abbrev Y :=  p H (M d)

theorem x_eq (n) (h : n ≤ d) : x H n = p H (i d n h) := by simp only [x,min_eq_left h]
theorem x_val (n) (h : n ≤ d) : ev H (x H n) = τ H n := by rw [x_eq H n h,eval,qi]

theorem conic (n) (h : n+1 < d) : x H (n+1) * x H (n+1) = x H n * x H (n+2) := by
  refine PureCone.ext _ (deg₂ H _ _) (deg₂ H _ _) ?_
  change ev H (x H (n+1) * x H (n+1)) = ev H (x H n * x H (n+2))
  rw [map_mul,map_mul,x_val H _ (by omega),x_val H _ (by omega),x_val H _ (by omega),←τ_add,←τ_add]
  congr 1;omega


variable (I:Ideal (PureCone.Ring (q H))) (t:∀n,x H n∈I)
include t

theorem polynomialPower (n k:ℕ) (h:k≤n*d) :
    ∃z∈grading H n,ev H z=τ H k ∧ (0<n → z∈I):=by
  induction n generalizing k with
  | zero=>
    have e:k=0:=by omega
    refine ⟨1,SetLike.one_mem_graded _,by rw [e,map_one,Nat.cast_zero,τ_zero],by omega⟩
  | succ n ih=>
    rw [Nat.succ_mul] at h
    have w:k-d≤n*d:=by omega
    obtain ⟨z,hz,g,_⟩:=ih _ w
    let a:=min k d
    refine ⟨z*x H a,SetLike.mul_mem_graded hz (deg H _),?_,fun _=>I.mul_mem_left _ (t _)⟩
    rw [map_mul,g,x_val H a (min_le_right ..),←τ_add]
    congr 1;dsimp [a];omega

theorem polynomialValue (n:ℕ) (hn:0<n) (v:P) (e:v.natDegree≤n*d) :
    ∃z∈grading H n,z∈I ∧ ev H z=c H.t (incl v):=by
  let f:Fin (v.natDegree+1)→_:=fun j=>(polynomialPower H I t n j.val (le_trans (by omega) e)).choose
  have h (j:Fin (v.natDegree+1)):f j∈grading H n ∧ ev H (f j)=τ H j.val ∧ (0<n→f j∈I) :=
    (polynomialPower H I t n j.val (le_trans (by omega) e)).choose_spec
  refine ⟨∑j,v.coeff j.val • f j,Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (h j).1,?_,?_⟩
  · refine I.sum_mem fun j _=>?_
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ ((h j).2.2 hn)
  have a:=congrArg ((c H.t).comp incl) (Polynomial.as_sum_range_C_mul_X_pow v)
  rw [map_sum,←Fin.sum_univ_eq_sum_range] at a
  rw [map_sum]
  refine (Finset.sum_congr rfl fun j _=>?_).trans a.symm
  rw [map_smul,(h j).2.1,←Polynomial.algebraMap_eq,←Algebra.smul_def,map_smul,AlgHom.comp_apply,map_pow,incl_X,T_pow,mul_one]

end SharpPeriods.PureMonicProj
