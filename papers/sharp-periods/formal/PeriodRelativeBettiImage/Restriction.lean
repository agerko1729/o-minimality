module

public import PeriodRelativeBettiImage.Constant

@[expose] public section

/-!
# Local lifting of constants from a closed subspace
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf

variable {X Y : TopCat.{0}} (i : Y ⟶ X) (hi : Topology.IsClosedEmbedding i)

include hi in
theorem restrict_local {U : Opens X} (a : sectionAt (target i).presheaf U) {x : X} (hx : x ∈ U) :
    ∃ V : Opens X, ∃ _ : x ∈ V, ∃ h : V ≤ U, ∃ b : ℂ,
      (restriction i).app (op V) b = cut (target i).presheaf h a := by
  by_cases he : x ∈ range i
  · obtain ⟨y,rfl⟩ := he
    obtain ⟨W,hW,f,b,hb⟩ := local_rep (scalars Y) (U := overOpen i U) a (x := y) hx
    obtain ⟨o,ho,eq⟩ := hi.isEmbedding.isInducing.isOpen_iff.mp W.2
    let V := (⟨o,ho⟩ : Opens X) ⊓ U
    have hxv : i y ∈ V := ⟨(Set.ext_iff.mp eq y).mpr hW,hx⟩
    have hv : overOpen i V ≤ W := fun z hz => (Set.ext_iff.mp eq z).mp hz.1
    refine ⟨V,hxv,inf_le_right,b,?_⟩
    let F := germs (scalars Y)
    change toLocal (scalars Y) (overOpen i V) b = cut F (hv.trans f) a
    calc
      _ = cut F hv (toLocal (scalars Y) W b) := cut_local (scalars Y) hv b
      _ = cut F hv (cut F f a) := congrArg (cut F hv) hb
      _ = _ := (ConcreteCategory.congr_hom (F.map_comp (homOfLE f).op (homOfLE hv).op) a).symm
  · let V := (⟨(range i)ᶜ,hi.isClosed_range.isOpen_compl⟩ : Opens X) ⊓ U
    refine ⟨V,⟨he,hx⟩,inf_le_right,0,section_ext (constant Y) (overOpen i V) _ _ ?_⟩
    exact fun y hy => False.elim (hy.1 (mem_range_self y))

include hi in
/-- Restriction onto the pushed constant sheaf is a sheaf epimorphism,
including at points outside the image. -/
theorem restrict_epi : Epi (restrict i) := by
  constructor
  intro A g h eq
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun a => section_ext A U.unop _ _ fun x hx => ?_
  obtain ⟨V,hV,f,b,he⟩ := restrict_local i hi a hx
  apply A.presheaf.germ_ext V hV (homOfLE f) (homOfLE f)
  have hg := ConcreteCategory.congr_hom (g.hom.naturality (homOfLE f).op) a
  have hh := ConcreteCategory.congr_hom (h.hom.naturality (homOfLE f).op) a
  have e : (restriction i) ≫ g.hom = (restriction i) ≫ h.hom := by
    rw [← restrict_comm i]
    exact (Category.assoc _ _ _).trans ((congrArg (fun z : constant X ⟶ A =>
      toSheafify (J X) (scalars X) ≫ z.hom) eq).trans (Category.assoc _ _ _).symm)
  exact hg.symm.trans ((congrArg (g.hom.app (op V)) he.symm).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app e (op V)) b).trans
      ((congrArg (h.hom.app (op V)) he).trans hh)))

end SharpPeriods.RelativeBetti.Image
