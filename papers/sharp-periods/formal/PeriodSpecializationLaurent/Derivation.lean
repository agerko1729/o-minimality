module

public import Mathlib.Algebra.Polynomial.Laurent
public import PeriodSpecializationOrigin.Theorem

@[expose] public section

/-!
# Extending derivations to Laurent coefficients
-/

namespace SharpPeriods.SpecializationLaurent

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode AlgebraicBundleForms AlgebraicBundleRelative

set_option autoImplicit false

noncomputable section

/-!
## The structure sheaf under an arbitrary exact coframe
-/

section lScalar

open scoped Classical
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))

def empty : Coframe.Coordinates ℂ R (Fin n ⊕ Empty) where
  frame := D.frame ∘ Equiv.sumEmpty _ _
  x := D.x ∘ Equiv.sumEmpty _ _
  commute _ _ := D.commute _ _
  base _ := D.base _
  dual i j := by simp [D.dual,(Equiv.sumEmpty (Fin n) Empty).injective.eq_iff]
  unique U V h t := D.unique U V h (fun i => t (.inl i))

abbrev ordinary := op D (Equiv.refl _)

theorem regular [Algebra.Smooth ℂ R] : Regular (ordinary D) := by
  let C := AlgebraicBundlePush.Complex.zero (ordinary D)
  have h : Adapted D (empty D) := ⟨fun _ => rfl⟩
  let X := AlgebraicBundleForms.start D (Equiv.refl _)
  let l : C.E ≃ₗ[ℂ] Alt.Space Empty R := X.code
  have he (v) : l (C.d v) = Alt.delta (Cartan.rel (empty D).frame) (l v) := X.delta v
  have hp (i v) : l (C.ops.x i v) = along (Affine.coordinate (empty D) (.inl i)) (l v) := X.x i v
  have hq (i v) : l (C.ops.d i v) = along (Affine.field (empty D) (.inl i)) (l v) := X.d i v
  have hu : Regular C.op := SpecializationGrades.inject (h.linear l he hp hq)
    ((h.compare l he).bijective (l.trans (h.code.restrictScalars ℂ)).bijective).1
    (AlgebraicBundleDescent.regular D h.submersive)
  have hi : Injective C.cls := by
    intro v w eq
    obtain ⟨z,hz⟩ := (C.equality v w).mp eq
    exact Subtype.ext (sub_eq_zero.mp hz.symm)
  exact (SpecializationGrades.inject C.act hi hu).image _ C.z_linear (fun v => ⟨⟨v,rfl⟩,rfl⟩)

end lScalar

/-!
## The punctured graph ambient is smooth
-/

section lRing

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev L (R : Type) [CommRing R] := LaurentPolynomial R
theorem smooth [Algebra.Smooth ℂ R] : Algebra.Smooth ℂ (L R) := by
  have : IsScalarTower ℂ (Polynomial R) (L R) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [LaurentPolynomial.algebraMap_apply,Polynomial.algebraMap_apply]
    exact (Polynomial.toLaurent_C _).symm
  have : Algebra.Smooth R (Polynomial R) := ⟨inferInstance,inferInstance⟩
  have : Algebra.Etale (Polynomial R) (L R) := Algebra.Etale.of_isLocalizationAway Polynomial.X
  have : Algebra.Smooth ℂ (Polynomial R) := Algebra.Smooth.comp ℂ R (Polynomial R)
  have : Algebra.Smooth (Polynomial R) (L R) := inferInstance
  exact Algebra.Smooth.comp ℂ (Polynomial R) (L R)

end lRing

/-!
## Extending derivations to Laurent coefficients
-/

section lLinear

open AddMonoidAlgebra
variable {R : Type} [CommRing R] [Algebra ℂ R]

variable {M : Type} [AddCommGroup M] [Module ℂ M]

def expand (u : ℤ → R →ₗ[ℂ] M) : L R →ₗ[ℂ] M :=
  (Finsupp.lsum ℂ u).comp (coeffLinearEquiv ℂ).toLinearMap

theorem expands (u : ℤ → R →ₗ[ℂ] M) (k : ℤ) (v : R) : expand u (single k v) = u k v :=
  Finsupp.lsum_single ℂ u k v

variable (d : Derivation ℂ R R) (y : R)

def operator : Module.End ℂ (L R) :=
  expand fun k => (lsingle k).comp d.toLinearMap + (lsingle (k-1)).comp (Polynomials.mult ℂ ((k:R)*y))

theorem monomial (k : ℤ) (v : R) :
    operator d y (single k v) = single k (d v) + single (k-1) ((k:R)*y*v) := expands _ _ _

theorem rule (u v : L R) : operator d y (u*v) = operator d y u*v + u*operator d y v := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x z h g => rw [add_mul,map_add,h,g,map_add,add_mul,add_mul]; abel
  | single j a =>
    induction v using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x z h g => rw [mul_add,map_add,h,g,map_add,mul_add,mul_add]; abel
    | single k b =>
      rw [single_mul_single,monomial,monomial,monomial,add_mul,mul_add]
      simp only [single_mul_single,show j-1+k=j+k-1 by omega,← add_sub_assoc]
      have h : d (a*b) = d a*b + a*d b := by simp only [d.leibniz,smul_eq_mul]; ring
      have he : ((j+k:ℤ):R)*y*(a*b) = (j:R)*y*a*b + a*((k:R)*y*b) := by push_cast; ring
      rw [h,he,single_add,single_add]
      abel

def direction : Lattice.RingDerivative (L R) := ⟨(operator d y).toAddMonoidHom,rule d y⟩

theorem constant (x : R) : (direction d y).op (LaurentPolynomial.C x) = LaurentPolynomial.C (d x) := by
  change operator d y (single 0 x) = single 0 (d x)
  rw [monomial]; simp

theorem variable' : (direction d y).op (LaurentPolynomial.T 1) = LaurentPolynomial.C y := by
  change operator d y (single 1 1) = single 0 y
  rw [monomial]; simp

theorem base (a : ℂ) : (direction d y).op (algebraMap ℂ (L R) a) = 0 := by
  rw [LaurentPolynomial.algebraMap_apply,constant,d.map_algebraMap,map_zero]

end lLinear

end
end SharpPeriods.SpecializationLaurent
