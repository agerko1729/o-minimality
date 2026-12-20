module

public import PeriodAlgebraicBundle.FieldPoint
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

@[expose] public section

/-!
# Factoring a field-valued point through an immersion by its image in the Zariski space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X)

theorem residue_iso : IsIso (f.residueFieldMap x) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(f.residueFieldMap x).hom.injective,fun b => ?_⟩
  obtain ⟨a,rfl⟩ := X.residue_surjective x b
  obtain ⟨c,rfl⟩ := f.stalkMap_surjective x a
  exact ⟨Y.residue (f x) c,ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f x) c⟩

variable {L : Type} [Field L]

theorem factor (g : Spec (CommRingCat.of L) ⟶ Y) (h : f x = g (IsLocalRing.closedPoint L)) :
    ∃ u : Spec (CommRingCat.of L) ⟶ X, u ≫ f = g := by
  let _ := residue_iso f x
  let a := Scheme.descResidueField (Scheme.stalkClosedPointTo g)
  let b := inv (f.residueFieldMap x) ≫ (Scheme.residueFieldCongr h).hom ≫ a
  refine ⟨Spec.map b ≫ X.fromSpecResidueField x,?_⟩
  rw [Category.assoc,← f.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Category.assoc,← Spec.map_comp,show f.residueFieldMap x ≫ b = _ from IsIso.hom_inv_id_assoc _ _,
    Spec.map_comp,Category.assoc,Scheme.residueFieldCongr_fromSpecResidueField]
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L Y g

variable {S T : Schemes.Space} (i : S ⟶ T) [IsImmersion i.left] [Algebra ℂ L] (p : FieldPoint T L)

theorem through (h : p.center ∈ range i.left) : ∃ q : FieldPoint S L, q ≫ i = p := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨u,hu⟩ := factor i.left x p.left hx
  exact ⟨Over.homMk u (by rw [← i.w,← Category.assoc,hu,p.w]),Over.OverMorphism.ext hu⟩

end SharpPeriods.RelativeBetti.DiscMonodromy
