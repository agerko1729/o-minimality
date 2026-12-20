module

public import PeriodAlgebraicBundleLine.Sheet

@[expose] public section

/-! # The inverse graph of a principal localization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open MvPolynomial AlgebraicBundleResidue
namespace Sheet
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R]
    (Z : Sheet K R I)
namespace Away
variable (b : R) (S : Type) [CommRing S] [Algebra R S] [Algebra K S] [IsScalarTower K R S]
abbrev map := IsScalarTower.toAlgHom K R S
def z := fun i => map (K := K) S (Z.chart.z i)
def eqn (_ : Unit) : MvPolynomial (Z.A ⊕ Unit) K := rename Sum.inl (Z.onto b).choose * X (.inr ()) - 1
theorem left (p : MvPolynomial Z.A K) :
    aeval (z Z S) p = map (K := K) S (aeval Z.chart.z p) := (comp_aeval_apply _ _ _).symm

variable [IsLocalization.Away b S]
def inv (_ : Unit) : S := IsLocalization.Away.invSelf b

theorem inv_mul : algebraMap R S b * inv b S () = 1 := IsLocalization.Away.mul_invSelf _

theorem eval (i) : aeval (Sum.elim (z Z S) (inv b S)) (eqn Z b i) = 0 := by
  rw [eqn,map_sub,map_mul,map_one,aeval_X,aeval_rename]
  change aeval (z Z S) _ * inv b S () - 1 = 0
  rw [left,(Z.onto b).choose_spec]
  exact sub_eq_zero.mpr (inv_mul b S)

theorem jac : IsUnit (Blocks.diagonal (z Z S) (inv b S) (eqn Z b)).det := by
  rw [Matrix.det_unique]
  unfold Blocks.diagonal
  dsimp only [default]
  rw [eqn,map_sub,pderiv_mul,AlgebraicBundleShear.outside Sum.inl _ (by simp)]
  simp only [zero_mul,zero_add,pderiv_X_self,mul_one,Derivation.map_one_eq_zero,sub_zero,aeval_rename]
  change IsUnit (aeval (z Z S) _)
  rw [left,(Z.onto b).choose_spec]
  exact IsLocalization.Away.algebraMap_isUnit b

variable [Fintype I]
def frame := Coordinates.localized Z.frame (map (K := K) S) (Coordinates.away R S b)
def chart : Chart (frame Z b S) (Z.A ⊕ Unit) where
  z := Sum.elim (z Z S) (inv b S)
  q := Blocks.join Z.chart.q (eqn Z b)
  unit := by
    have h : jacobian (z Z S) Z.chart.q = (map (K := K) S).mapMatrix (jacobian Z.chart.z Z.chart.q) := by
      ext i j; exact left Z S _
    have hi : IsUnit (jacobian (z Z S) Z.chart.q).det := by
      rw [h,← AlgHom.map_det]; exact Z.chart.unit.map _
    exact eqDet _ (Blocks.unit _ _ _ _ hi (eqDet _ (jac Z b S)))
  label := ⟨fun i => Sum.inl (Z.chart.label i),Sum.inl_injective.comp Z.chart.label.injective⟩
  value i := by
    change aeval _ (Blocks.join _ _ (.inl (Z.chart.label i))) = _
    rw [Blocks.eval_left,left,Z.chart.value]; rfl
  zero i hi := by
    rcases i with i|i
    · rw [Blocks.eval_left,left,Z.chart.zero i (by rintro ⟨j,rfl⟩; exact hi ⟨j,rfl⟩),map_zero]
    exact eval Z b S i

def sheet : Sheet K S I where
  frame := frame Z b S
  A := Z.A ⊕ Unit
  chart := chart Z b S
  onto y := by
    obtain ⟨n,x,h⟩ := IsLocalization.Away.surj b y
    obtain ⟨p,hp⟩ := Z.onto x
    refine ⟨rename Sum.inl p * X (.inr ())^n,?_⟩
    rw [map_mul,map_pow,aeval_X,aeval_rename]
    change aeval (z Z S) _ * inv b S () ^ n = y
    rw [left,hp]
    change algebraMap R S x * _ = y
    rw [← h,mul_assoc,← mul_pow,inv_mul,one_pow,mul_one]
  solutions v h := by
    obtain ⟨f,hf⟩ := Z.solutions (v ∘ Sum.inl) (by
      intro i hi
      have H := h (.inl i) (by rintro ⟨j,hj⟩; exact hi ⟨j,Sum.inl_injective hj⟩)
      change MvPolynomial.eval v (rename Sum.inl (Z.chart.q i)) = _ at H
      rwa [eval_rename] at H)
    have hp : f b * v (.inr ()) = 1 := by
      have H := h (.inr ()) (by rintro ⟨j,hj⟩; exact Sum.inl_ne_inr hj)
      change MvPolynomial.eval v (eqn Z b ()) = 0 at H
      rw [eqn,map_sub,map_one,sub_eq_zero,map_mul,eval_X,eval_rename,← hf] at H
      change aeval (fun i => f (Z.chart.z i)) (Z.onto b).choose * _ = _ at H
      rwa [← comp_aeval_apply,(Z.onto b).choose_spec] at H
    have hu : IsUnit (f b) := IsUnit.of_mul_eq_one _ hp
    let g : S →ₐ[K] K := IsLocalization.Away.liftAlgHom b hu
    have hg (r : R) : g (algebraMap R S r) = f r := IsLocalization.Away.lift_eq _ hu r
    refine ⟨g,funext fun i => ?_⟩
    rcases i with i|⟨⟩
    · exact (hg _).trans (congrFun hf i)
    change g (inv b S ()) = v (.inr ())
    apply mul_left_cancel₀ hu.ne_zero
    rw [hp,← hg,← map_mul,inv_mul,map_one]

end Away
def away [Fintype I] (b : R) : Sheet K (Localization.Away b) I := Away.sheet Z b _
end Sheet

end SharpPeriods.AlgebraicBundleLine


end

/-! ## A nonsingular parameter is a non-zero-divisor -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra K R]
theorem nonzerodiv [IsNoetherianRing R] (D : Derivation K R R) (x : R) (hd : D x = 1) :
    ∀ y, x*y=0 → y=0 := by
  let A := fun n : ℕ => (LinearMap.mulLeft R (x^n)).ker
  have inc (n) : A n ≤ A (n+1) := by
    intro y h
    change x^n*y=0 at h
    change x^(n+1)*y=0
    rw [pow_succ',mul_assoc,h,mul_zero]
  obtain ⟨_,⟨n,rfl⟩,h⟩ := exists_maximal_of_wellFoundedGT (fun t => t ∈ range A) ⟨_,0,rfl⟩
  have H : A (n+1) ≤ A n := h ⟨_,rfl⟩ (inc n)
  have ad (y) (hy : y ∈ A n) : D y ∈ A n := by
    apply H
    change x^(n+1)*D y=0
    have e := inc n hy
    change x^(n+1)*y=0 at e
    change x^n*y=0 at hy
    have t := congrArg D e
    simp only [Derivation.leibniz,Derivation.leibniz_pow,hd,Nat.add_sub_cancel,smul_eq_mul,
      mul_one,nsmul_eq_mul,map_zero] at t
    linear_combination t - ((n+1:ℕ):R)*hy
  have clear (k : ℕ) (hk : A n ≤ A k) : A n ≤ A 0 := by
    induction k with
    | zero => exact hk
    | succ k ih =>
      refine ih fun y hy => ?_
      have v := hk (ad y hy)
      have w := hk hy
      change x^(k+1)*D y = 0 at v
      change x^(k+1)*y = 0 at w
      have r := congrArg D w
      simp only [Derivation.leibniz,Derivation.leibniz_pow,hd,Nat.add_sub_cancel,smul_eq_mul,
        mul_one,nsmul_eq_mul,map_zero,v,zero_add] at r
      have du : IsUnit ((k+1:ℕ) : R) := by
        rw [← map_natCast (algebraMap K R)]
        exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero k)).map _
      change x^k*y=0
      apply du.mul_left_cancel
      linear_combination r
  intro y hy
  have b : y ∈ A (n+1) := by
    change x^(n+1)*y=0
    rw [pow_succ,mul_assoc,hy,mul_zero]
  have w := clear n le_rfl (H b)
  change x^0*y=0 at w
  simpa using w

namespace Sheet
variable {I : Type} (X : Sheet K R (Option I)) (a : K)
theorem param_regular : ∀ y, X.param a * y=0 → y=0 := by
  have := X.finiteType
  have := Algebra.FiniteType.isNoetherianRing K R
  exact nonzerodiv (X.frame.component none) _ (X.horizontal a)
end Sheet

end SharpPeriods.AlgebraicBundleLine
