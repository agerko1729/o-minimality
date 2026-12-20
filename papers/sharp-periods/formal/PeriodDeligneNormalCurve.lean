module

public import PeriodDeligneLocalCurve
public import PeriodSpecializationTraits.Etale
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section

/-! # A uniformizer in the original affine ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalCurve
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDedekindDomain A]
omit [Algebra ℂ A] [Algebra.FiniteType ℂ A] in
theorem parameter (q:Ideal A) [q.IsPrime] (hq:q≠⊥) :
    ∃a,Irreducible (algebraMap A (Localization.AtPrime q) a) := by
  let B := Localization.AtPrime q
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq B
  obtain ⟨r,t⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj q.primeCompl r
  exact ⟨a,e ▸ (irreducible_mul_isUnit (IsLocalization.map_units B b)).mpr t⟩

omit [IsDedekindDomain A] in
theorem residue (q:Ideal A) [q.IsMaximal] : Module.Finite ℂ q.ResidueField := by
  have : Algebra.FiniteType ℂ q.ResidueField := Algebra.FiniteType.of_surjective
    (IsScalarTower.toAlgHom ℂ A q.ResidueField) (q.algebraMap_residueField_surjective)
  exact finite_of_finite_type_of_isJacobsonRing ℂ q.ResidueField

theorem nonzero (q:Ideal A) [q.IsMaximal] (h:Algebra.trdeg ℂ A=1) : q≠⊥ := by
  intro t
  have := residue q
  have i : Injective (algebraMap A q.ResidueField) := by
    rw [RingHom.injective_iff_ker_eq_bot,Ideal.ker_algebraMap_residueField,t]
  have : Module.Finite ℂ A := Module.Finite.of_injective (IsScalarTower.toAlgHom ℂ A q.ResidueField).toLinearMap i
  exact one_ne_zero (h.symm.trans trdeg_eq_zero)
end SharpPeriods.DeligneNormalCurve


end

/-! ## The local parameter gives an étale map to the affine line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalCurve
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDedekindDomain A]
open IsLocalRing
theorem localSmooth (q:Ideal A) [q.IsMaximal] (h:Algebra.trdeg ℂ A=1) :
    ∃d∉q,Algebra.Smooth ℂ (Localization.Away d) := by
  let B := Localization.AtPrime q
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A (nonzero q h) B
  obtain ⟨a,ha⟩ := parameter q (nonzero q h)
  let R := Polynomial ℂ
  let g : R→ₐ[ℂ]A := Polynomial.aeval a
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := .of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have i : Function.Injective (algebraMap R A) := transcendental_iff_injective.mp fun z =>
    ha.not_isUnit ((isAlgebraic_iff_isIntegral.mp z).isUnit
      (fun n => ha.ne_zero (n ▸ map_zero _)) |>.map (algebraMap A B))
  have : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr i
  let p := q.under R
  have ht : Irreducible (algebraMap R B Polynomial.X) := by
    rw [IsScalarTower.algebraMap_apply R A B,show algebraMap R A Polynomial.X=a from Polynomial.aeval_X a]
    exact ha
  have hh (x:R) : algebraMap R B x∈maximalIdeal B ↔ x∈p := by
    rw [IsScalarTower.algebraMap_apply R A B,IsLocalization.AtPrime.to_map_mem_maximal_iff B q]
    rfl
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have : CharZero p.ResidueField := charZero_of_injective_ringHom
    ((algebraMap R p.ResidueField).comp (algebraMap ℂ R)).injective
  have := residue q
  have : Module.Finite p.ResidueField q.ResidueField := Module.Finite.of_restrictScalars_finite ℂ _ _
  have : Algebra.IsUnramifiedAt R q := (Algebra.isUnramifiedAt_iff_map_eq R p q).mpr ⟨inferInstance,by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr fun x hx => (hh x).mpr hx
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht,Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ ((hh _).mp ((mem_maximalIdeal _).mpr ht.not_isUnit))⟩
  have : Algebra.IsEtaleAt R q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat q
  obtain ⟨d,hd,hd'⟩ := Algebra.exists_etale_of_isEtaleAt (R:=R) q
  have : Algebra.Smooth ℂ R := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℂ Unit)
  exact ⟨d,hd,Algebra.Smooth.comp ℂ R (Localization.Away d)⟩
end SharpPeriods.DeligneNormalCurve


end

/-! ## Smoothness without a chosen coordinate projection -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNormalCurve
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDedekindDomain A]
theorem smooth (h:Algebra.trdeg ℂ A=1) : Algebra.Smooth ℂ A := by
  let S : Set A := {d|Algebra.Smooth ℂ (Localization.Away d)}
  have u : Ideal.span S=⊤ := by
    by_contra v
    obtain ⟨q,z,t⟩ := (Ideal.span S).exists_le_maximal v
    obtain ⟨d,r,w⟩ := localSmooth q h
    exact r (t (Ideal.subset_span w))
  apply RingHom.smooth_algebraMap.mp
  apply RingHom.Smooth.ofLocalizationSpanTarget (algebraMap ℂ A) S u
  rintro ⟨d,hd⟩
  rw [←IsScalarTower.algebraMap_eq,RingHom.smooth_algebraMap]
  exact hd

theorem dimension (h:Algebra.trdeg ℂ A=1) : SmoothOfRelativeDimension 1 (affine A).hom := by
  have := smooth h
  exact PureSerre.dimension (PureIntrinsic.degree.symm.trans h)

theorem normal (B:Type) [CommRing B] [Algebra ℂ B] [IsDomain B] [Algebra.FiniteType ℂ B]
    [IsIntegrallyClosed B] (h:Algebra.trdeg ℂ B=1) : SmoothOfRelativeDimension 1 (affine B).hom := by
  have := DeligneLocalCurve.dimension h
  have := Algebra.FiniteType.isNoetherianRing ℂ B
  have : IsDedekindRing B := {}
  exact dimension h

structure Claims : Prop where
  smooth : ∀(B:Type) [CommRing B] [Algebra ℂ B] [IsDomain B] [Algebra.FiniteType ℂ B]
    [IsIntegrallyClosed B],Algebra.trdeg ℂ B=1 → SmoothOfRelativeDimension 1 (affine B).hom
theorem verified : Claims := ⟨@normal⟩
end SharpPeriods.DeligneNormalCurve
