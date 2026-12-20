module

public import PeriodDeligneIrreducibleComponents

@[expose] public section

/-! # Intrinsic dimension zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveDimension
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)
variable (X) [AlgebraicGeometry.IsIntegral X.left]
theorem domain (C:Chart X) [Nonempty (affine C.ring).left] : IsDomain C.ring := by
  have := isIntegral_of_isOpenImmersion C.enter.left
  exact (affine_isIntegral_iff C.ring).mp this
theorem point (z:degree X=0) : Subsingleton (↥X.left) := by
  have unique (x:X.left) : x=genericPoint X.left := by
    obtain ⟨C,y,rfl⟩ := DeligneSmoothCompletion.contains x
    have : Nonempty (affine C.ring).left := ⟨y⟩
    have := domain X C
    have := trdeg_eq_zero_iff.mp ((DeligneDimensionOne.chartDegree X C).trans z)
    have : Algebra.IsIntegral ℂ C.ring := by infer_instance
    have u := IsAlgClosed.algebraMap_bijective_of_isIntegral (k:=ℂ) (K:=C.ring)
    let f := specMap (Algebra.ofId ℂ C.ring)
    have : IsIso f.left := isIso_SpecMap_iff.mpr u
    have : Subsingleton (↥(affine ℂ).left) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    have : Subsingleton (↥(affine C.ring).left) := f.left.isOpenEmbedding.injective.subsingleton
    have : Nonempty C.enter.left.opensRange := ⟨⟨_,mem_range_self y⟩⟩
    obtain ⟨w,hw⟩ := DeligneGenericNormalization.generic X.left C.enter.left.opensRange
    exact (congrArg C.enter.left (Subsingleton.elim y w)).trans hw
  exact ⟨fun x y => (unique x).trans (unique y).symm⟩

theorem finite [LocallyOfFiniteType X.hom] (z:degree X=0) : Finite (Point X) := by
  have := point X z
  exact Finite.of_injective (origin (X:=X)) origin_injective

end SharpPeriods.DeligneCurveDimension


end

/-! ## Krull dimension bounds the transcendence degree of every component -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveDimension
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)
def Small (X:Space) := topologicalKrullDim X.left≤1
def Types (X:Space) [AlgebraicGeometry.IsIntegral X.left] := Curve X ∨ degree X=0

theorem upper (A:Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.FiniteType ℂ A]
    (s:ringKrullDim A≤1) : Algebra.trdeg ℂ A≤1 := by
  obtain ⟨n,f,i,t⟩ := exists_integral_inj_algHom_of_fg ℂ A
  have g : n≤1 := by exact_mod_cast (SpecializationDimension.lower f i).trans s
  let R := MvPolynomial (Fin n) ℂ
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : Algebra.IsIntegral R A := ⟨t⟩
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr i
  rw [←trdeg_add_eq ℂ R,trdeg_eq_zero (R:=R),add_zero]
  simpa [R,MvPolynomial.trdeg_of_isDomain] using (show (n:Cardinal.{0})≤1 by exact_mod_cast g)

theorem types (X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom] (s:Small X) :
    Types X := by
  obtain ⟨C,y,_⟩ := DeligneSmoothCompletion.contains (genericPoint X.left)
  have : Nonempty (affine C.ring).left := ⟨y⟩
  have := domain X C
  have u : ringKrullDim C.ring≤1 := by
    rw [←PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact C.enter.left.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans s
  have h : degree X≤1 := (DeligneDimensionOne.chartDegree X C) ▸ upper C.ring u
  exact h.eq_or_lt.imp_right Cardinal.lt_one_iff.mp

def Curves (X:Space) := ∀i:Index X,Types (piece i)
theorem curves [LocallyOfFiniteType X.hom] (s:Small X) : Curves X :=
  fun i => types (piece i) ((enter i).left.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans s)

end SharpPeriods.DeligneCurveDimension


end

/-! ## The exceptional locus where components meet is finite -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveDimension
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)
variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom] (s:Curves X)
abbrev subset (i:Index X) := range (along (enter i))
include s in
theorem intersect (i j:Index X) (v:i≠j) : (subset i∩subset j).Finite := by
  let f := enter i
  have n:f.left ⁻¹' j.val≠univ := by
    intro p
    have w : i.val⊆j.val := by
      rw [←show range f.left=i.val from support _]
      rintro x ⟨y,rfl⟩;exact show y ∈ f.left ⁻¹' j.val from p.symm ▸ mem_univ _
    exact v (Subtype.ext (le_antisymm w (i.prop.2 j.prop.1 w)))
  have z : (f.left ⁻¹' j.val).Finite := by
    rcases s i with h | h
    · exact DeligneCurveConductor.closed (piece i) h ((isClosed_of_mem_irreducibleComponents _ j.prop).preimage f.left.continuous) n
    have := point (piece i) h
    exact toFinite _
  have a : (pre f (subset j)).Finite := by
    refine (z.preimage (origin_injective (X:=piece i)).injOn).subset ?_
    intro x hx
    change along f x∈range (along (enter j)) at hx
    rw [enter,DeligneClosedSupports.points] at hx
    exact hx
  exact (a.image (along f)).subset (fun _ ⟨⟨x,h⟩,t⟩ => ⟨x,show along f x∈subset j from h.symm ▸ t,h⟩)

def exceptional (X:Space) : Mark X := ⋃(i:Index X) (j:Index X) (_:i≠j),subset i∩subset j
include s in
theorem fin [CompactSpace X.left] : (exceptional X).Finite :=
  Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.finite_iUnion fun h => intersect s i j h

structure Claims : Prop where
  components : ∀(X:Space) [LocallyOfFiniteType X.hom],Small X → Curves X
  exceptional : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom],
    Curves X → (DeligneCurveDimension.exceptional X).Finite
theorem verified : Claims := ⟨fun _ _ => curves,fun _ _ _ _ s => fin s⟩

end SharpPeriods.DeligneCurveDimension
