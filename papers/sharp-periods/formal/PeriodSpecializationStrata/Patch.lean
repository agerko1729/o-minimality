module

public import Mathlib.RingTheory.Smooth.Field
public import PeriodSmoothBase.Smooth
public import PeriodSpecializationHolonomic.Theorem
public import PeriodSpecializationStrata.Partition

@[expose] public section

/-!
# Unique lifting of points with values in every field
-/

namespace SharpPeriods.SpecializationStrata

open Function

set_option autoImplicit false

noncomputable section

/-!
## Generic smooth framed localizations over the complex numbers
-/

section Smooth

open SpecializationEtale SpecializationBoundary

variable {A : Type} [CommRing A]

theorem multiply (B C : Type) [CommRing B] [CommRing C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] (x : A) [IsLocalization.Away x B] (y : B) [IsLocalization.Away y C]
    (hy : y ≠ 0) : ∃ z : A, z ≠ 0 ∧ IsLocalization.Away (x*z) C := by
  obtain ⟨⟨a,t⟩,he⟩ := IsLocalization.surj (Submonoid.powers x) y
  obtain ⟨u,hu⟩ := IsLocalization.map_units B t
  have hd : Associated y (algebraMap A B a) := ⟨u,by rwa [hu]⟩
  have : IsLocalization.Away (algebraMap A B a) C := IsLocalization.Away.of_associated hd
  refine ⟨a,?_,?_⟩
  · intro eq
    rw [eq,map_zero] at hd
    exact hy (zero_dvd_iff.mp hd.symm.dvd)
  · rw [mul_comm]
    exact IsLocalization.Away.mul B C x a

variable (A) [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]

theorem generic_smooth : ∃ a : A, a ≠ 0 ∧ Algebra.IsStandardSmooth ℂ (Open a) := by
  have : Algebra.FinitePresentation ℂ A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.EssFiniteType ℂ (FractionRing A) := Algebra.EssFiniteType.comp ℂ A _
  have : Algebra.IsSmoothAt ℂ (⊥ : Ideal A) := by
    change Algebra.FormallySmooth ℂ (Localization (⊥ : Ideal A).primeCompl)
    rw [Ideal.primeCompl_bot]
    exact Algebra.FormallySmooth.of_perfectField (L := FractionRing A)
  exact Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℂ (⊥ : Ideal A)

omit [Algebra.FiniteType ℂ A] [IsDomain A] in
theorem standard [Algebra.IsStandardSmooth ℂ A] : ∃ n, Nonempty (Frame ℂ A (Fin n)) := by
  obtain ⟨n,t,d,h⟩ := Variation.SmoothBase.standard_coordinates A
  exact ⟨n,⟨(Frame.space ℂ (Fin n)).transport (MvPolynomial.aeval t) (SpecializationModules.etale h)⟩⟩

end Smooth

/-!
## Locally closed smooth affine patches and their structure maps
-/

section Piece

open SpecializationEtale SpecializationBoundary

variable (A : Type) [CommRing A] [Algebra ℂ A]

structure Piece where
  ideal : Ideal A
  [prime : ideal.IsPrime]
  denom : A
  nz : denom ∉ ideal
  B : Type
  [ring : CommRing B]
  [algebra : Algebra ℂ B]
  [coeff : Algebra (A ⧸ ideal) B]
  [tower : IsScalarTower ℂ (A ⧸ ideal) B]
  [localization : IsLocalization.Away (Ideal.Quotient.mk ideal denom) B]
  [smooth : Algebra.Smooth ℂ B]
  dimension : ℕ
  frame : Frame ℂ B (Fin dimension)

attribute [instance] Piece.prime Piece.ring Piece.algebra Piece.coeff Piece.tower Piece.localization Piece.smooth

namespace Piece
variable {A} (W : Piece A)

instance domain : IsDomain W.B :=
  IsLocalization.Away.isDomain W.B (x := Ideal.Quotient.mk W.ideal W.denom) (fun h => W.nz (Ideal.Quotient.eq_zero_iff_mem.mp h))

def set : Set (PrimeSpectrum A) := region W.ideal W.denom

def map : A →ₐ[ℂ] W.B :=
  (IsScalarTower.toAlgHom ℂ (A ⧸ W.ideal) W.B).comp (Ideal.Quotient.mkₐ ℂ W.ideal)

theorem nonempty : W.set.Nonempty := ⟨⟨W.ideal,W.prime⟩,le_rfl,W.nz⟩

theorem unit : IsUnit (W.map W.denom) := IsLocalization.Away.algebraMap_isUnit (S := W.B) (Ideal.Quotient.mk W.ideal W.denom)

theorem zero {x : A} (hx : x ∈ W.ideal) : W.map x = 0 := by
  change algebraMap _ _ (Ideal.Quotient.mk W.ideal x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

end Piece

end Piece

/-!
## Unique lifting of points with values in every field
-/

section Point

variable {A L : Type} [CommRing A] [Algebra ℂ A] [Field L] [Algebra ℂ L]

def point (f : A →ₐ[ℂ] L) : PrimeSpectrum A := PrimeSpectrum.comap f.toRingHom ⟨⊥,inferInstance⟩

namespace Piece
variable (W : Piece A) (f : A →ₐ[ℂ] L)

theorem coordinates : Variation.Coordinates W.frame.u W.frame.dual := by
  refine ⟨fun i j => ?_,W.frame.span⟩
  rw [W.frame.acts]
  split_ifs <;> rfl

theorem belongs (j : W.B →ₐ[ℂ] L) : point (j.comp W.map) ∈ W.set := by
  refine ⟨fun x hx => ?_,(W.unit.map j).ne_zero⟩
  change j (W.map x) = 0
  rw [W.zero hx,map_zero]

theorem factors : point f ∈ W.set ↔ ∃! j : W.B →ₐ[ℂ] L, j.comp W.map = f := by
  constructor
  · intro hf
    let F := Ideal.Quotient.liftₐ W.ideal f (fun _ h => hf.1 h)
    let z := Ideal.Quotient.mk W.ideal W.denom
    have h : IsUnit (F z) := isUnit_iff_ne_zero.mpr hf.2
    let j : W.B →ₐ[ℂ] L := IsLocalization.Away.liftAlgHom z h
    have he : j.comp W.map = f := by
      apply AlgHom.ext
      intro x
      exact IsLocalization.Away.lift_eq z h (Ideal.Quotient.mk W.ideal x)
    refine ⟨j,he,fun j' hj => ?_⟩
    apply IsLocalization.algHom_ext (Submonoid.powers z)
    apply AlgHom.ext
    rintro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun (hj.trans he.symm) x
  · rintro ⟨j,rfl,_⟩
    exact W.belongs j

end Piece

end Point

end
end SharpPeriods.SpecializationStrata
