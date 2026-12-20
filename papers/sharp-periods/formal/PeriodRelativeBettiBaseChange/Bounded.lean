module

public import PeriodRelativeBettiBaseChange.Cochains
public import PeriodRelativeBettiPerverse.Bounded
public import PeriodRelativeBettiRational.Compare

@[expose] public section

/-!
# Boundedness and finite stalks for the original proper relative direct image
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {S : Space} [LocallyOfFiniteType S.hom] (A : Position S)

theorem finite (x : Point S) (h : Good A x) : FiniteDimensional ℚ (stalk A x) := by
  let _ := finite_fibers A.p A.i A.k x
  let _ := Scalar.rational_finite (A.space.pair x) A.k
  exact (@asIso _ _ _ _ _ h).toLinearEquiv.symm.finiteDimensional

theorem vanish (h : ∀ x, Good A x) (hz : ∀ x,Subsingleton (A.fiber x)) : IsZero A.higher := by
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero (sheaf A)).mpr
  intro x
  exact (ModuleCat.isZero_iff_subsingleton.mpr (hz x)).of_iso (@asIso _ _ _ _ _ (h x))

theorem high (h : ∀ x, Good A x) (hz : ∀ x,Subsingleton (betti A.p A.i x A.k)) :
    IsZero A.higher ∧ IsZero (Image.cohomology A.p A.i A.k) := by
  have hv : IsZero A.higher := vanish A h fun x => by
    let _ : Subsingleton (RelativeBetti.H (A.space.pair x) A.k) := hz x
    let _ : Subsingleton (Cohomology (A.space.pair x) A.k) := inferInstanceAs
      (Subsingleton (Module.Dual ℂ (RelativeBetti.H (A.space.pair x) A.k)))
    exact ((Scalar.injective _ _).comp (Scalar.identify ℚ _ _).injective).subsingleton
  exact ⟨hv,((Rational.complexify _).map_isZero hv).of_iso (Rational.compareHigher A.p A.i A.k).symm⟩

variable (B : Node S)

def Bounded (n : ℕ) :=
  (Perverse.imageQ B.p B.i).IsGE 0 ∧ (Perverse.imageQ B.p B.i).IsLE ((n:ℤ)-1) ∧
    (Perverse.imageC B.p B.i).IsGE 0 ∧ (Perverse.imageC B.p B.i).IsLE ((n:ℤ)-1)

theorem bounded_by [IsProper B.p.left] {n : ℕ} (h : Perverse.BoundedBy B.p B.i n) : Bounded B n := by
  have hi (k : ℕ) (hk : n ≤ k) := high (pos B k) (scheme_good _) (fun x => h x k hk)
  refine ⟨Perverse.positive _ _ (Rational.scheme B.p B.i),(DerivedCategory.isLE_iff _ _).mpr fun k hk => ?_,
    Perverse.positive _ _ (Rational.schemeC B.p B.i),(DerivedCategory.isLE_iff _ _).mpr fun k hk => ?_⟩
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    exact (hi m (by omega)).1
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  exact (hi m (by omega)).2

theorem bounded [CompactSpace S.left] [IsProper B.p.left] : ∃ n,Bounded B n := by
  obtain ⟨n,hn⟩ := Degrees.bound B.p B.i
  exact ⟨n,bounded_by B hn⟩

end SharpPeriods.RelativeBetti.BaseChange
