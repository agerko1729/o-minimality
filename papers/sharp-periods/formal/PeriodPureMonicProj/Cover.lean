module

public import PeriodPureMonicProj.Polynomial

@[expose] public section

/-! # Two standard affine opens cover every point of the projective scheme -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)

theorem Ydegree (n:ℕ): Y H^n∈grading H n:=by
  simpa only [nsmul_eq_mul,Nat.cast_id,mul_one] using SetLike.pow_mem_graded n (deg H (M d))

theorem Ypower (I:Ideal (PureCone.Ring (q H))) (t:∀n,x H n∈I):Y H^(m+1)∈I:=by
  have a (j:Fin (m+1)):∃z∈grading H (m+1),z∈I ∧ ev H z=c H.t (incl (expansion H (m+1) j))*ψ H^j.val:=by
    have e:j.val≤m+1:=le_of_lt j.isLt
    obtain ⟨z,hz,w,k⟩:=polynomialValue H I t (m+1-j.val) (by omega) _ (bound H (m+1) j e)
    refine ⟨z*Y H^j.val,?_,I.mul_mem_right _ w,?_⟩
    · simpa only [Nat.sub_add_cancel e] using SetLike.mul_mem_graded hz (Ydegree H j.val)
    rw [map_mul,k,map_pow,eval,qm]
  choose z h w e using a
  have b:Y H^(m+1)=∑j,z j:=by
    refine PureCone.ext _ (Ydegree H _) (Submodule.sum_mem _ fun j _=>h j) ?_
    change ev H (Y H^(m+1))=ev H (∑j,z j)
    rw [map_pow,eval,qm,map_sum]
    exact (expand H _).trans (Finset.sum_congr rfl fun j _=>(e j).symm)
  rw [b]
  exact I.sum_mem fun j _=>w j

theorem irrelevant (I : Ideal (PureCone.Ring (q H))) (h : I.IsPrime)
    (a : p H (W d) ∈ I) (b : p H (E d) ∈ I) (j : Index d) : p H j ∈ I := by
  have u (n : ℕ) : x H n ∈ I := by
    induction n with
    | zero => rw [x_eq H 0 (by omega)]; exact a
    | succ n t =>
      by_cases v : n+1<d
      · have e : x H (n+1) * x H (n+1) ∈ I := by rw [conic H n v];exact I.mul_mem_right _ t
        exact (h.mem_or_mem e).elim id id
      simpa only [x,min_eq_right (show d ≤ n+1 by omega),E] using b
  rcases cases j with ⟨n,t,rfl⟩ | rfl
  · rw [←x_eq];exact u _
  exact h.mem_of_pow_mem (m+1) (Ypower H I u)

theorem covered : PureProj.Covered (grading H) (p H) (W d) (E d) := by
  have e := SmoothProj.original_cover (p H) (grading H) (deg H) (PureCone.onto (q H))
  intro z
  have hz : z ∈ ⨆ j, AlgebraicGeometry.Proj.basicOpen (grading H) (p H j) := by rw [e];trivial
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  rw [AlgebraicGeometry.Proj.mem_basicOpen] at hj
  rw [AlgebraicGeometry.Proj.mem_basicOpen,AlgebraicGeometry.Proj.mem_basicOpen]
  by_contra! u
  exact hj (irrelevant H z.asHomogeneousIdeal.toIdeal z.isPrime u.1 u.2 j)

end SharpPeriods.PureMonicProj
