module

public import PeriodSpecializationPush.Polynomial

@[expose] public section

/-!
# The arithmetic criterion under integration and restriction
-/

namespace SharpPeriods.SpecializationPush

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Frobenius relations on a vector annihilated by the relative differential
-/

section pSplit

namespace Axis

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {n : ℕ}
  {P : Weyl K (n+1) M} {D : Module.End K M} (A : Axis P D) (Q : Weyl K n N) {e : Fin (n+1) → Symbol n}
  (r : Relation P e A.x) (p : ℕ) (v : N)

theorem unsigned (j : ℕ) (w : M) : (A.X ^ j) (A.sign^j • w) = (P.action A.x ^ j) w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ' A.sign,mul_smul,Module.End.mul_apply,map_zsmul,ih,
      map_zsmul,← reverse,pow_succ',Module.End.mul_apply]

def expansion : ℕ →₀ N := ∑ j ∈ r.I, Finsupp.single (p*j) (A.sign^(p*j) • (r.a j).op Q.action p v)

theorem coefficient (hp : 0 < p) {j : ℕ} (hj : j ∈ r.I) :
    A.expansion Q r p v (p*j) = A.sign^(p*j) • (r.a j).op Q.action p v := by
  rw [expansion,Finsupp.finsetSum_apply,Finset.sum_eq_single j]
  · exact Finsupp.single_eq_same
  · intro i _ hij
    exact Finsupp.single_eq_of_ne (fun h => hij (Nat.eq_of_mul_eq_mul_left hp h.symm))
  · exact fun h => (h hj).elim

theorem compute (f : N →ₗ[K] M) (hf : AlgebraicBundlePush.Linear Q P.tail f) :
    A.interpret f (A.expansion Q r p v) =
      ∑ j ∈ r.I, (P.action A.x ^ (p*j)) ((r.a j).op P.tail.action p (f v)) := by
  rw [expansion,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [A.single,map_zsmul,A.unsigned,compose f hf]

end Axis

end pSplit

/-!
## Kernel stability under projection and restriction
-/

section pKernel

namespace Axis
variable {K M N : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {n : ℕ} {P : Weyl K (n+1) M} {D : Module.End K M} (A : Axis P D) {Q : Weyl K n N} (f : N →ₗ[K] M)
  (hf : AlgebraicBundlePush.Linear Q P.tail f) (hz : ∀ v, D (f v) = 0) (hi : Injective f)
include A hf hz hi

theorem sub (h : Criterion P) : Criterion Q := by
  intro e
  obtain ⟨r⟩ := relation P e A.x h
  obtain ⟨j,hj⟩ := r.ne
  obtain ⟨k,hk⟩ := r.homogeneous j hj
  refine ⟨r.q j,k,r.nz j hj,hk,?_⟩
  intro v
  obtain ⟨J,hJ⟩ := r.equation (f v)
  obtain ⟨L,hL⟩ := A.extract f hf hz hi J
  refine ⟨L,hJ.mono fun p hp hpr => ?_⟩
  obtain ⟨w,hw,he⟩ := hp hpr
  obtain ⟨u,hu,hu'⟩ := hL p hpr.ne_zero (A.expansion Q r p v) w hw
    ((A.compute Q r p v f hf).trans he) (p*j)
  rw [A.coefficient Q r p v hpr.pos hj] at hu'
  refine ⟨A.sign^(p*j) • u,L.L.toAddSubgroup.zsmul_mem hu _,?_⟩
  rw [smul_comm,← hu',← mul_smul,← mul_pow,A.square,one_pow,one_smul]
  rfl

end Axis

variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

theorem Axis.kernel {D : Module.End K M} (A : Axis P D) (hi : P.tail.Invariant D) (h : Criterion P) :
    Criterion (P.tail.submodule D.ker (P.tail.invariant_ker D hi)) :=
  A.sub D.ker.subtype (fun i v => (P.tail.act_sub _ _ i v).symm) (fun v => v.prop) Subtype.val_injective h

theorem kernel (h : Criterion P) : Criterion P.kernel := Axis.kernel P (integration P) P.invariant h

theorem restrict_ker (h : Criterion P) (hp : P.tail.Invariant (P.x 0)) :
    Criterion (P.tail.submodule (P.x 0).ker (P.tail.invariant_ker _ hp)) :=
  Axis.kernel P (restriction P) hp h

end pKernel

/-!
## The arithmetic criterion under integration and restriction
-/

section pClaims

structure Claims : Prop where
  integrate : ∀ (K M : Type) [Field K] [CharZero K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K (n+1) M), Criterion P → Criterion P.kernel ∧ Criterion P.cokernel
  restrict : ∀ (K M : Type) [Field K] [CharZero K] [AddCommGroup M] [Module K M] (n : ℕ)
    (P : Weyl K (n+1) M), Criterion P →
      Criterion (P.tail.submodule (P.x 0).ker (P.tail.invariant_ker _ (invariant P))) ∧
      Criterion (P.tail.quotient (P.x 0).range (P.tail.invariant_range _ (invariant P)))

theorem verified : Claims where
  integrate _ _ _ _ _ _ _ P h := ⟨kernel P h,cokernel P h⟩
  restrict _ _ _ _ _ _ _ P h := ⟨restrict_ker P h (invariant P),restrict_coker P h (invariant P)⟩

end pClaims

end
end SharpPeriods.SpecializationPush
