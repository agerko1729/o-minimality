module

public import PeriodDeligneClosedSupports

@[expose] public section

/-! # Reduced closed subschemes and their universal property -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIrreducibleComponents
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports
variable (Z:Closeds X.left)
instance reduced : AlgebraicGeometry.IsReduced (source Z).left := by
  apply (AlgebraicGeometry.IsReduced.iff_of_openCover _ (ideal Z).subschemeCover.openCover).mpr
  intro U
  change X.left.affineOpens at U
  have h : ((ideal Z).ideal U).IsRadical := by
    rw [ideal,IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  have := (Ideal.isRadical_iff_quotient_reduced _).mp h
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(X.left,U.val) ⧸ (ideal Z).ideal U)))
  infer_instance

open CategoryTheory.Limits in
theorem lifts (f:Y⟶X) [AlgebraicGeometry.IsReduced Y.left] (h:range f.left⊆Z) :
    ∃g:Y⟶source Z,g≫inclusion Z=f := by
  let a := (inclusion Z).left
  let b := pullback.snd a f.left
  have : AlgebraicGeometry.Surjective b := ⟨by
    apply range_eq_univ.mp
    rw [show range b=f.left ⁻¹' range a from Scheme.Pullback.range_snd _ _,show range a=_ from support Z]
    exact eq_univ_of_forall fun y => h (mem_range_self y)⟩
  have : IsIso b := isIso_of_isClosedImmersion_of_surjective b
  let g := inv b≫pullback.fst a f.left
  have t:g≫a=f.left := by
    dsimp only [g]
    rw [Category.assoc,pullback.condition,←Category.assoc,show inv b≫pullback.snd a f.left=𝟙 _ from IsIso.inv_hom_id b,Category.id_comp]
  exact ⟨Over.homMk g (by rw [←(inclusion Z).w,←Category.assoc,t,f.w]),Over.OverMorphism.ext t⟩

end SharpPeriods.DeligneIrreducibleComponents


end

/-! ## Integral components of a complex scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIrreducibleComponents
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports
abbrev Index (X:Space) := ↥(irreducibleComponents X.left)
def setOf (i:Index X) : Closeds X.left := ⟨i.val,isClosed_of_mem_irreducibleComponents _ i.prop⟩
abbrev piece (i:Index X) := source (setOf i)
abbrev enter (i:Index X) := inclusion (setOf i)

instance pieces [LocallyOfFiniteType X.hom] [CompactSpace X.left] : Finite (Index X) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  exact (finite_irreducibleComponents_of_isNoetherian (X:=X.left)).to_subtype

instance integral (i:Index X) : AlgebraicGeometry.IsIntegral (piece i).left := by
  let f := (enter i).left
  have s : IsIrreducible (range f) := by
    rw [show range f=i.val from support _]
    exact i.prop.1
  have := isIrreducible_iff_irreducibleSpace.mp s
  let e := f.isClosedEmbedding.isEmbedding.toHomeomorph.symm
  have h := (IrreducibleSpace.isIrreducible_univ (range f)).image e e.continuous.continuousOn
  rw [image_univ,range_eq_univ.mpr e.surjective] at h
  have : PreirreducibleSpace (piece i).left := ⟨h.2⟩
  have : IrreducibleSpace (piece i).left := ⟨⟨h.1.choose⟩⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem factors [AlgebraicGeometry.IsIntegral Y.left] (f:Y⟶X) :
    ∃(i:Index X) (g:Y⟶piece i),g≫enter i=f := by
  have h := (IrreducibleSpace.isIrreducible_univ Y.left).image _ f.left.continuous.continuousOn
  rw [image_univ] at h
  obtain ⟨Z,t,v⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ h
  exact ⟨⟨Z,t⟩,lifts _ f v⟩

theorem covers [LocallyOfFiniteType X.hom] (x:Point X) : ∃i:Index X,x∈range (along (enter i)) := by
  refine ⟨⟨_,irreducibleComponent_mem_irreducibleComponents (origin x)⟩,?_⟩
  rw [enter,DeligneClosedSupports.points];exact mem_irreducibleComponent

end SharpPeriods.DeligneIrreducibleComponents


end

/-! ## The component partition and factorization of integral maps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIrreducibleComponents
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports
structure Claims : Prop where
  components : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left],
    Finite (Index X) ∧ (∀i:Index X,AlgebraicGeometry.IsIntegral (piece i).left) ∧
    (∀x:Point X,∃i:Index X,x∈range (along (enter i)))
  factors : ∀(X Y:Space) [AlgebraicGeometry.IsIntegral Y.left] (f:Y⟶X),
    ∃(i:Index X) (g:Y⟶piece i),g≫enter i=f
theorem verified : Claims := ⟨fun _ _ _ => ⟨pieces,integral,covers⟩,fun _ _ _ => factors⟩
end SharpPeriods.DeligneIrreducibleComponents
