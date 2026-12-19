module

public import PeriodSmoothProjective.Cover

@[expose] public section

/-!
# Closed immersions in projective coordinates induce surjective chart maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Pair

open scoped BigOperators

open MvPolynomial Koszul Proj

variable {ι K R T : Type} [LinearOrder ι] [Field K] [CommRing R] [Algebra K R]
  [CommRing T] [Algebra K T]

/-- Sending the named homogeneous coordinates to the corresponding
coordinates on the subvariety suffices. -/
structure Map (K : Type) [Field K] [Algebra K R] [Algebra K T] (p : ι → R) (q : ι → T) where
  hom : R →ₐ[K] T
  rule : ∀ i, hom (p i) = q i

namespace Map

variable {p : ι → R} {q : ι → T} (A : Map K p q) (S : Face ι)

omit [LinearOrder ι] in
theorem prod : A.hom (prodAt p S.val) = prodAt q S.val := by simp only [prodAt,map_prod,A.rule]

def base : R →ₐ[K] Loc q S := (IsScalarTower.toAlgHom K T _).comp A.hom

omit [LinearOrder ι] in
theorem basic_unit : IsUnit (A.base S (prodAt p S.val)) := by
  change IsUnit (incl q S (A.hom _))
  rw [A.prod]
  exact IsLocalization.Away.algebraMap_isUnit _

def ambient : Loc p S →ₐ[K] Loc q S := IsLocalization.Away.liftAlgHom _ (A.basic_unit S)

omit [LinearOrder ι] in
theorem value_incl (x : R) : A.ambient S (incl p S x) = incl q S (A.hom x) :=
  IsLocalization.Away.lift_eq _ (A.basic_unit S) x

omit [LinearOrder ι] in
theorem value_coord (i : ι) : A.ambient S (coord p S i) = coord q S i := by
  change A.ambient S (incl p S (p i)) = _
  rw [value_incl,A.rule]

omit [LinearOrder ι] in
theorem value_ratio (i j : ι) (h : j ∈ S.val) :
    A.ambient S (ratio p S i j h) = ratio q S i j h := by
  apply (unit q S h).mul_right_cancel
  rw [clear,← A.value_coord S j,← map_mul,clear,value_coord]

def charts : chart K p S →ₐ[K] chart K q S :=
  ((A.ambient S).comp (chart K p S).val).codRestrict _ (by
    have h : chart K p S ≤ (chart K q S).comap (A.ambient S) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i,j,hj,rfl⟩
      change A.ambient S (ratio p S i j hj) ∈ chart K q S
      rw [value_ratio]
      exact (frac K q S i j hj).prop
    exact fun x => h x.prop)

omit [LinearOrder ι] in
theorem ratios (i j : ι) (h : j ∈ S.val) : A.charts S (frac K p S i j h) = frac K q S i j h :=
  Subtype.ext (A.value_ratio S i j h)

omit [LinearOrder ι] in
theorem surjective : Function.Surjective (A.charts S) := by
  intro x
  refine Proj.induction K q S (P := fun y => ∃ z, A.charts S z = y) (fun i j hj => ⟨_,A.ratios _ _ _ hj⟩)
    (fun c => ⟨_,(A.charts S).commutes c⟩) ?_ ?_ x
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨u+v,map_add _ _ _⟩
  · rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩; exact ⟨u*v,map_mul _ _ _⟩

theorem eval (i : ι) (f : MvPolynomial ι K) : A.charts (basic i) (value p i f) = value q i f := by
  have he : (A.charts (basic i)).comp (value p i) = value q i := by
    ext j : 1
    simp only [AlgHom.comp_apply,value_X,ratios]
  exact AlgHom.congr_fun he f

omit [LinearOrder ι] in
theorem homogeneous (f : MvPolynomial ι K) : A.hom (aeval p f) = aeval q f := by
  have he : A.hom.comp (aeval p) = aeval q := by
    ext j : 1
    simp only [AlgHom.comp_apply,aeval_X,A.rule]
  exact AlgHom.congr_fun he f

end Map

end SharpPeriods.SmoothProj.Pair
