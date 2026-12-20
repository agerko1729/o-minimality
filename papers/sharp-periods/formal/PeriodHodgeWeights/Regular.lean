module

public import PeriodHodgeWeights.Simplex

@[expose] public section

/-!
# Regular algebraic minors on every affine chart
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open scoped AffineRings
variable {W : Flag P} (hw : RationalFlat W) (C : Chart D.M) (f g : Fin r → Fin C.r)

open RationalMorphism (storage store)
open RationalEtale
variable (hf : DefinableFrames D.F)
include hw hf

theorem defined : RationalSections.Defined (storage C) (field D C f g W) := by
  refine (RationalMorphism.witness (component D hw C f g hf)).iff' fun z => ⟨?_,?_⟩
  · rintro ⟨s,hs,he⟩
    exact ⟨_,(store C _ z).mpr (C.read_char s (C.part_sub s hs)),he⟩
  rintro ⟨x,hx,he⟩
  have hi : Grid.join z ∈ C.full.part := by
    rw [← (store C _ z).mp hx]
    exact (all_points _ _ C.coordinates _).mpr (C.Q.char_solves x)
  let s : C.Pieces := sheet C.full ⟨_,hi⟩
  have hs : Grid.join z ∈ (C.part s).part := by rw [C.part_eq]; exact mem_connectedComponentIn hi
  have hv : C.char s (Grid.join z) = x :=
    (storage C).injective (((store C _ z).mpr (C.read_char s hi)).trans hx.symm)
  exact ⟨s,hs,hv.symm ▸ he⟩

theorem regular : ∃! a : C.ring, ∀ x ∈ Op.locus C.U, product D W C f g x = Op.value C.U a x := by
  have hh := holomorphic D hw C f g
  have hg := RationalSections.generic (SpecializationModules.etale C.coordinates) (defined D hw C f g hf) hh
  obtain ⟨v,hv,hu⟩ := AlgebraicBundleExtension.remove C.coordinates (approach D C hh) hg
  refine ⟨v,fun x hx => ?_,fun a ha => hu _ fun z => ?_⟩
  · rw [Op.value_eq _ _ hx,← hv,field,comp_apply,Op.point_char]
  exact (ha _ (Op.mem ..)).trans (RationalMorphism.value _ z _)

end SharpPeriods.HodgeWeights
