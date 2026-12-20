module

public import PeriodAlgebraicBundleCut
public import PeriodGenericSmooth
public import PeriodSpecializationStrata.Patch

@[expose] public section

/-! # Generic smoothness of a diagram and its base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRealization

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
open Subcover
variable (S : Rings K G)

theorem extend_smooth (a : K) (i) [Algebra.FiniteType ℂ K]
    [Algebra.Smooth K (Loc (algebraMap K (S.R i) a))] : Algebra.Smooth (Loc a) ((tensor (Loc a) S).R i) := by
  let B := Loc a
  let A := entry B S i
  let _ : Algebra (S.R i) A := Algebra.TensorProduct.rightAlgebra
  let e := (IsLocalization.Away.tensorRightEquiv (S.R i) a B).restrictScalars K
  have : Algebra.Smooth K A := Algebra.Smooth.of_equiv e.symm
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  have : IsNoetherianRing B := inferInstance
  have : Algebra.FinitePresentation B A := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType K B A)
  have : Algebra.FormallySmooth B A := Algebra.FormallySmooth.of_restrictScalars K B A
  exact ⟨inferInstance,inferInstance⟩

def Model (p : K →ₐ[ℂ] L) (k : ℕ) := ∃ (U : Rings L G) (v : Morphism p S U),
  (∀ i,Algebra.Smooth L (U.R i)) ∧ v.Cartesian ∧ Nonempty (Ready U k)

variable [Algebra.FiniteType ℂ K] [IsDomain K] [∀ i,Algebra.Smooth ℂ (S.R i)]
theorem restrict : ∃ a : K,a ≠ 0 ∧ ∀ b,a ∣ b → Algebra.IsStandardSmooth ℂ (Loc b) ∧
    ∀ i,Algebra.Smooth (Loc b) ((tensor (Loc b) S).R i) := by
  choose x hx hg using fun i => GenericSmooth.shrink K (S.R i)
  obtain ⟨c,hc,he⟩ := SpecializationStrata.generic_smooth K
  refine ⟨c*∏i,x i,mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ => hx i),fun b h => ⟨?_,?_⟩⟩
  · obtain ⟨t,rfl⟩ := (dvd_mul_right c _).trans h
    exact SmoothProj.Pair.Good.product he t
  intro i
  have := hg i b ((Finset.dvd_prod_of_mem x (Finset.mem_univ i)).trans ((dvd_mul_left _ c).trans h))
  exact extend_smooth S b i

theorem dense (k : ℕ) : ∃ a : K,a ≠ 0 ∧ ∀ b,a ∣ b → Algebra.IsStandardSmooth ℂ (Loc b) ∧
    Model S (put ℂ b) k := by
  obtain ⟨a,ha,h⟩ := restrict S
  let B := Loc a
  let T := tensor B S
  have : IsDomain B := IsLocalization.Away.isDomain B ha
  have : Algebra.IsStandardSmooth ℂ B := (h a dvd_rfl).1
  have : ∀ i,Algebra.Smooth B (T.R i) := (h a dvd_rfl).2
  obtain ⟨I,_,⟨Y⟩⟩ := SmoothDescent.standard ℂ B
  let D := (Y.relabel (Fintype.equivFin I).symm).frame
  obtain ⟨t,ht,p⟩ := ready (S := T) D k
  obtain ⟨⟨z,d⟩,hd⟩ := IsLocalization.surj (Submonoid.powers a) t
  have hz : z ≠ 0 := by
    intro e
    apply ht
    apply (IsLocalization.map_units B d).mul_left_eq_zero.mp
    exact hd.trans ((congrArg (algebraMap K B) e).trans (map_zero _))
  refine ⟨a*z,mul_ne_zero ha hz,?_⟩
  rintro b ⟨y,hy⟩
  let r := z*y
  have hr : b = a*r := hy.trans (mul_assoc _ _ _)
  have hab : a ∣ b := ⟨r,hr⟩
  let C := Loc b
  let v := enlarge ℂ hab
  let _ := Localization.action v
  have := Localization.tower v
  have : IsLocalization.Away (put ℂ a r) C := AlgebraicBundleDescent.away ℂ hab hr
  have e : t ∣ put ℂ a r := by
    rw [show r=z*y from rfl,map_mul]
    exact (show t ∣ put ℂ a z from ⟨_,hd.symm⟩).mul_right _
  refine ⟨(h b hab).1,?_⟩
  rw [← enlarge_comp ℂ hab]
  exact ⟨tensor C T,(incl B S).comp (incl C T),smooth C T,(cartesian B S).comp (cartesian C T),p C _ e⟩

end SharpPeriods.AlgebraicBundleRealization
