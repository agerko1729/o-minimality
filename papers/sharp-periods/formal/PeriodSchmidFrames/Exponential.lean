module

public import PeriodSchmidFrames.Orthogonal
public import PeriodBoundaryTransport

@[expose] public section

/-!
# The exponential on a true quotient commutes with projection
-/

noncomputable section

namespace SharpPeriods.SchmidFrames

open Set Function Matrix Filter
open Exponential (Mat)
open Hodge (Vec upper CoverFrame)
open scoped Classical ComplexOrder Matrix.Norms.Operator Topology
set_option autoImplicit false

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {R : ℕ} {M : Mat R} (Y : CoverFrame V M)


open NormedSpace (exp)
variable {r : ℕ} {L U : Submodule ℂ (Vec R)}

theorem exp_intertwine (f : Vec R →+ Vec r) {A : Mat R} {N : Mat r} {j : ℕ}
    (a : A^j=0) (n : N^j=0) (p : BoundaryTransport.Preserves U A)
    (b : ∀ x∈U,f (x ᵥ* A)=N *ᵥ f x) {x : Vec R} (h : x∈U) :
    f (x ᵥ* exp A)=exp N *ᵥ f x := by
  have e (k : ℕ) : f (x ᵥ* A^k)=N^k *ᵥ f x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ A,pow_succ' N,← vecMul_vecMul,b _ (p.pow k x h),ih,mulVec_mulVec]
  rw [BoundaryDisc.finite_exp _ a,BoundaryDisc.finite_exp _ n,IsNilpotent.exp_eq_sum a,IsNilpotent.exp_eq_sum n,
    vecMul_sum,sum_mulVec,map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [vecMul_smul,smul_mulVec,map_rat_smul,e]

variable (B : SchmidCoordinates.Frame L U r) {A : Mat R}
    (a : IsNilpotent A) (l : BoundaryTransport.Preserves L A) (u : BoundaryTransport.Preserves U A)

abbrev induced (A : Mat R) := B.matrix A.vecMulLinear

include l u in
theorem index {j : ℕ} (h : A^j=0) : induced B A ^ j=0 := by
  apply B.nil_index A.vecMulLinear l u
  rw [BoundaryTransport.vec_pow,h]
  apply LinearMap.ext
  exact fun v => vecMul_zero v

include a l u
theorem projected (w : ℂ) {v : Vec R} (hv : v∈U) :
    B.q (v ᵥ* BoundaryDisc.power A w)=exp (w • induced B A) *ᵥ B.q v := by
  obtain ⟨j,hj⟩ := a
  have p : (w • A)^j=0 := by rw [smul_pow,hj,smul_zero]
  have q : (w • induced B A)^j=0 := by rw [smul_pow,index B l u hj,smul_zero]
  refine exp_intertwine B.q.toAddMonoidHom p q (u.smul w) ?_ hv
  intro x hx
  change B.q (x ᵥ* (w • A))=(w • induced B A) *ᵥ B.q x
  rw [vecMul_smul,map_smul,smul_mulVec]
  exact congrArg (w • ·) (B.acts A.vecMulLinear l hx).symm

theorem deck_exp (w : ℂ) : exp (w • induced B A)=B.matrix (BoundaryDisc.power A w)ᵀ.mulVecLin := by
  apply Hodge.matrix_ext
  intro v
  rw [B.matrix_apply]
  change _=B.q ((BoundaryDisc.power A w)ᵀ *ᵥ B.s v)
  rw [mulVec_transpose,projected B a l u w (B.mem v),B.right]


end SharpPeriods.SchmidFrames
