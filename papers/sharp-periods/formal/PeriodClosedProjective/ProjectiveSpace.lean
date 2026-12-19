module

public import PeriodSmoothProjective.Geometry

@[expose] public section

/-!
# Smoothness of projective space and the affine criterion on a standard graded scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory

variable {ι K : Type} [Field K] [LinearOrder ι] [Fintype ι]

section Grading

variable {R : Type} [CommRing R] [Algebra K R]
  (𝒜 : ℕ → Submodule K R) [GradedRing 𝒜] (p : ι → R) (u : ∀ i, p i ∈ 𝒜 1)
  (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))

include u g in
theorem smooth_iff : AlgebraicGeometry.Smooth (structureMap 𝒜) ↔ SmoothProj.Smooth K p := by
  constructor
  · intro h
    exact from_scheme 𝒜 p u g
  · intro h
    let C := chooseCover h
    let a := Proj.standard K p 𝒜 u g
    let V := (C.affineOpenCover 𝒜 a u g).openCover
    have (j : V.I₀) : IsAffine (V.X j) := by change IsAffine (Spec _); infer_instance
    refine HasRingHomProperty.of_source_openCover (P := @AlgebraicGeometry.Smooth) V (fun j => ?_)
    apply (HasRingHomProperty.iff_of_isAffine (P := @AlgebraicGeometry.Smooth)).mp
    change AlgebraicGeometry.Smooth (C.spec 𝒜 a (basic j) ≫ structureMap 𝒜)
    rw [C.spec_base,HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
    have := C.smooth j
    exact RingHom.smooth_algebraMap.mpr inferInstance

end Grading

namespace Coordinates

variable (K) (i : ι)

abbrev Free := MvPolynomial {j : ι // j ≠ i} K

def axis (j : ι) : Free K i := if h : j = i then 1 else X ⟨j,h⟩

def insert : Free K i →ₐ[K] Ring K (X : ι → MvPolynomial ι K) i := aeval (fun j => value X i (X j.val))

omit [Fintype ι] in
theorem insert_axis (j : ι) : insert K i (axis K i j) = value X i (X j) := by
  by_cases h : j = i
  · subst j
    rw [axis,dite_eq_left rfl,map_one,value_self]
  · rw [axis,dite_eq_right h,insert,aeval_X]

omit [Fintype ι] in
theorem pivot_unit : IsUnit ((aeval (axis K i)) (prodAt (X : ι → MvPolynomial ι K) (basic i).val)) := by
  rw [prod_basic,aeval_X,axis,dite_eq_left rfl]
  exact isUnit_one

def normalize : Proj.Loc (X : ι → MvPolynomial ι K) (basic i) →ₐ[K] Free K i :=
  IsLocalization.Away.liftAlgHom _ (pivot_unit K i)

omit [Fintype ι] in
theorem normalize_coord (j : ι) : normalize K i (Proj.coord X (basic i) j) = axis K i j :=
  (IsLocalization.Away.lift_eq _ (pivot_unit K i) (X j)).trans (aeval_X _ _)

def ratios : Ring K (X : ι → MvPolynomial ι K) i →ₐ[K] Free K i :=
  (normalize K i).comp (Proj.chart K X (basic i)).val

omit [Fintype ι] in
theorem ratios_axis (j : ι) : ratios K i (value X i (X j)) = axis K i j := by
  rw [value_X]
  have he := congrArg (normalize K i) (Proj.clear X (basic i) j i (at_basic i))
  rw [map_mul,normalize_coord,normalize_coord,show axis K i i = 1 by rw [axis,dite_eq_left rfl],mul_one] at he
  exact he

def polynomial : Free K i ≃ₐ[K] Ring K (X : ι → MvPolynomial ι K) i := by
  have h : (ratios K i).comp (insert K i) = AlgHom.id K (Free K i) := by
    ext j : 1
    rw [AlgHom.comp_apply,insert,aeval_X,ratios_axis,axis,dite_eq_right j.prop]
    rfl
  have he : (insert K i).comp (aeval (axis K i)) = value X i := by
    ext j : 1
    rw [AlgHom.comp_apply,aeval_X,insert_axis]
  refine AlgEquiv.ofBijective (insert K i) ⟨(show Function.LeftInverse (ratios K i) (insert K i)
    from AlgHom.congr_fun h).injective,fun x => ?_⟩
  obtain ⟨_,q,_,hq⟩ := represent X i x
  exact ⟨aeval (axis K i) q,(AlgHom.congr_fun he q).trans hq⟩

theorem standard : Algebra.IsStandardSmooth K (Ring K (X : ι → MvPolynomial ι K) i) :=
  Algebra.IsStandardSmooth.of_algEquiv (polynomial K i)

end Coordinates

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ambient smoothness assumption is automatic for projective space. -/
theorem projective_space : AlgebraicGeometry.Smooth (structureMap (homogeneousSubmodule ι K)) := by
  apply (smooth_iff _ X (fun i => isHomogeneous_X K i) (by rw [aeval_X_left]; exact Function.surjective_id)).mpr
  intro i
  have := Coordinates.standard K i
  infer_instance

end SharpPeriods.SmoothProj.Closed
