module

public import PeriodDeligneGeometry

@[expose] public section

/-! # The affine line punctured and marked along disjoint moving sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

/-- Infinity is a pole. The list names the finite poles. -/
structure Poles (B : Type) [CommRing B] (n : ℕ) where
  a : Fin n → B
  distinct : ∀i j,i≠j → IsUnit (a i-a j)

/-- The zeroth mark will be our reference point. -/
structure Marks (P : Poles B n) (m : ℕ) where
  b : Fin (m+1) → B
  distinct : ∀i j,i≠j → IsUnit (b i-b j)
  avoids : ∀i j,IsUnit (b j-P.a i)

namespace Poles
variable (P : Poles B n)

def map (f : B →+* A) : Poles A n where
  a i := f (P.a i)
  distinct i j h := by rw [← map_sub];exact (P.distinct i j h).map f

abbrev factor (i : Fin n) := X-C (P.a i)
def den := ∏i,P.factor i
abbrev Ring := Localization.Away P.den
abbrev lift := algebraMap (Polynomial B) P.Ring
abbrev c := algebraMap B P.Ring
def t := P.lift X
abbrev g (i : Fin n) := P.t - P.c (P.a i)

theorem constant (a : B) : P.lift (C a) = P.c a :=
  (IsScalarTower.algebraMap_apply B (Polynomial B) P.Ring a).symm
theorem value (i) : P.lift (P.factor i) = P.g i := by rw [factor,map_sub,constant];rfl
theorem monic : P.den.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (P.a i))
theorem injective : Injective P.lift :=
  IsLocalization.injective P.Ring (Submonoid.powers_le.mpr P.monic.mem_nonZeroDivisors)
theorem unit (i) : IsUnit (P.g i) := by
  rw [← P.value]
  exact IsLocalization.Away.isUnit_of_dvd P.den (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
def u (i : Fin n) := ((P.unit i).unit⁻¹ : P.Ringˣ).val
theorem mul (i) : P.g i * P.u i = 1 := (P.unit i).unit.mul_inv
theorem mul' (i) : P.u i * P.g i = 1 := (P.unit i).unit.inv_mul
theorem cancel (i) (x : P.Ring) : P.u i * (P.g i*x)=x := by rw [← mul_assoc,P.mul',one_mul]

theorem smooth : Algebra.Smooth B P.Ring := by
  have : Algebra.Smooth B (Polynomial B) := Algebra.Smooth.mk
  have : Algebra.Smooth (Polynomial B) P.Ring := inferInstance
  exact Algebra.Smooth.comp B (Polynomial B) P.Ring

theorem eval_den {x : B} (h : ∀i,IsUnit (x-P.a i)) : IsUnit (eval x P.den) := by
  unfold den
  rw [eval_prod]
  apply IsUnit.prod_iff.mpr
  intro i _
  simpa [factor] using h i

def at' (x : B) (h : ∀i,IsUnit (x-P.a i)) : P.Ring →ₐ[B] B :=
  IsLocalization.Away.liftAlgHom P.den (f := Polynomial.aeval x) (by
    rw [aeval_def,Algebra.algebraMap_self,eval₂_id];exact P.eval_den h)

theorem at_poly (x h p) : P.at' x h (P.lift p) = p.eval x := by
  rw [at',IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  simp

end Poles

namespace Marks
variable {P : Poles B n} (M : Marks P m)
def map (f : B →+* A) : Marks (P.map f) m where
  b j := f (M.b j)
  distinct i j h := by rw [← map_sub];exact (M.distinct i j h).map f
  avoids i j := by change IsUnit (f _ - f _);rw [← map_sub];exact (M.avoids i j).map f

abbrev at' (j) := P.at' (M.b j) (fun i => M.avoids i j)
abbrev Ring (B : Type) (m : ℕ) := Fin (m+1) → B
def eval : P.Ring →ₐ[B] Ring B m := AlgHom.pi M.at'

theorem at_poly (q : Polynomial B) (j) : M.eval (P.lift q) j=q.eval (M.b j) :=
  P.at_poly _ (fun i => M.avoids i j) q
theorem at_t (j) : M.eval P.t j=M.b j := (M.at_poly X j).trans eval_X
theorem at_g (i j) : M.eval (P.g i) j=M.b j-P.a i := by
  unfold Poles.g
  rw [map_sub,AlgHom.commutes,Pi.sub_apply,M.at_t];rfl
end Marks

end SharpPeriods.DeligneKummer


end

/-! ## Interpolation on all of the disjoint marks -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

namespace Marks
variable {P : Poles B n} (M : Marks P m)
def product (j : Fin (m+1)) := ∏i ∈ Finset.univ.erase j,(X-C (M.b i))

theorem unit (j : Fin (m+1)) : IsUnit ((M.product j).eval (M.b j)) := by
  rw [product,eval_prod]
  exact IsUnit.prod_iff.mpr (fun i hi => by
    rw [eval_sub,eval_X,eval_C]
    exact M.distinct j i (Finset.mem_erase.mp hi).1.symm)

theorem other {i j : Fin (m+1)} (e : i ≠ j) : (M.product j).eval (M.b i)=0 := by
  rw [product,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩) (by simp)

def term (j : Fin (m+1)) := C ((M.unit j).unit⁻¹ : Bˣ).val * M.product j

theorem term_eval (i j : Fin (m+1)) : (M.term j).eval (M.b i)=if i=j then 1 else 0 := by
  rw [term,eval_mul,eval_C]
  by_cases h : i=j
  · subst i
    rw [ite_eq_left rfl]
    exact (M.unit j).unit.inv_mul
  rw [ite_eq_right h,M.other h,mul_zero]

def interpolation (u : Ring B m) := ∑ j,C (u j) * M.term j

theorem interpolates (u : Ring B m) : M.eval (P.lift (M.interpolation u))=u := by
  funext i
  rw [M.at_poly,interpolation,eval_finsetSum]
  simp only [eval_mul,eval_C,M.term_eval,mul_ite,mul_one,mul_zero]
  simp

theorem onto : Surjective M.eval := fun u => ⟨_,M.interpolates u⟩

def ratio (i : Fin n) (j : Fin m) : Bˣ := (M.avoids i j.succ).unit*(M.avoids i 0).unit⁻¹
theorem ratio_mul (i j) : (M.ratio i j : B) * (M.b 0-P.a i)=M.b j.succ-P.a i :=
  congrArg (fun x : Bˣ => x.val) (mul_inv_cancel_right _ _)
end Marks

end SharpPeriods.DeligneKummer
