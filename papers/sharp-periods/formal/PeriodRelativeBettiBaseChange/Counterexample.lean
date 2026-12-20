module

public import PeriodRelativeBettiBaseChange.Failure
public import PeriodRelativeBettiBaseChange.Bounded
public import PeriodRelativeBettiBaseChange.Full
public import PeriodRelativeBettiBaseChange.Derived

@[expose] public section

/-!
# Failure of even abstract derived isomorphism for a punctured line
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes Set
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

namespace Example
abbrev B := target position (param 0)

theorem ground (z : Point (affine ℂ)) : z = 𝟙 _ := by
  apply Over.OverMorphism.ext
  have h := to_base z
  rw [show (affine ℂ).hom = 𝟙 Ground from Spec.map_id _] at h
  exact (Category.comp_id _).symm.trans h

instance absentPull : IsEmpty (Point B.X) := by
  refine ⟨fun z => ?_⟩
  exact absent ⟨_,(square_apply p (param 0) z).trans (by rw [ground (along (pr₂ p (param 0)) z),along,Category.id_comp])⟩

theorem zero_target : IsZero B.higher := by
  apply vanish
  · intro x
    apply closed
    intro W _
    rw [show W = ∅ from eq_empty_of_forall_notMem (fun x => isEmptyElim x),image_empty]
    exact isClosed_empty
  intro x
  exact empty (B.space.pair x) ⟨fun z => isEmptyElim (show Point B.X from ((B.space.iso x).hom.hom.right z).val)⟩

theorem not_higher :
    ¬Nonempty ((pullQ (param 0)).obj position.higher ≅ B.higher) := by
  rintro ⟨e⟩
  apply fails_pull
  exact (zero_target.eq_of_tgt e.hom (higher position (param 0))) ▸ e.isIso_hom

theorem not_derived :
    ¬Nonempty ((pullDerived (param 0)).obj (image position.toNode) ≅ image B.toNode) := by
  rintro ⟨e⟩
  exact not_higher ⟨(shift position.toNode (param 0) 0).symm ≪≫ (Lift.degree _ 0).mapIso e⟩

theorem not_full :
    ¬Nonempty ((pullQ (param 0)).mapDerivedCategory.obj (image position.toNode).obj ≅ (image B.toNode).obj) := by
  rintro ⟨e⟩
  let t := Lift.full (pullQ (param 0)) (model position.toNode)
  exact not_derived ⟨ObjectProperty.isoMk _ (t.symm ≪≫ e)⟩

end Example

end SharpPeriods.RelativeBetti.BaseChange
