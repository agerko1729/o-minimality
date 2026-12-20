module

public import PeriodRelativeBettiImage.Opens

@[expose] public section

/-!
# Local representatives before sheafification
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopCat.Presheaf TopologicalSpace Opposite
open scoped Topology

variable {X : TopCat.{0}} (F : Psh X) {U W : Opens X} {x : X}

abbrev sectionAt (V : Opens X) := F.obj (op V)
abbrev toLocal (V : Opens X) := (toSheafify (J X) F).app (op V)
abbrev cut (h : U ≤ W) := F.map (homOfLE h).op
abbrev germs : Psh X := CategoryTheory.sheafify (J X) F

theorem cut_local (h : U ≤ W) (a : sectionAt F W) :
    toLocal F U (cut F h a) = cut (germs F) h (toLocal F W a) :=
  ConcreteCategory.congr_hom ((toSheafify (J X) F).naturality (homOfLE h).op) a

theorem same {hu : x ∈ U} {hw : x ∈ W} (a : sectionAt F U) (b : sectionAt F W) :
    (germs F).germ U x hu (toLocal F U a) = (germs F).germ W x hw (toLocal F W b) ↔
      F.germ U x hu a = F.germ W x hw b := by
  let _ := stalkFunctor_map_unit_toSheafify_isIso x Mod F
  let m := (stalkFunctor Mod x).map (toSheafify (J X) F)
  have hi := (ModuleCat.mono_iff_injective m).mp inferInstance
  rw [← stalkFunctor_map_germ_apply,← stalkFunctor_map_germ_apply]
  exact hi.eq_iff

theorem local_rep (a : sectionAt (germs F) U) (hx : x ∈ U) :
    ∃ V : Opens X, ∃ _ : x ∈ V, ∃ h : V ≤ U, ∃ b : sectionAt F V,
      toLocal F V b = cut (germs F) h a := by
  let _ := stalkFunctor_map_unit_toSheafify_isIso x Mod F
  let m := (stalkFunctor Mod x).map (toSheafify (J X) F)
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective m).mp inferInstance ((germs F).germ U x hx a)
  obtain ⟨W,hW,b,rfl⟩ := F.exists_germ_eq w
  have he := (stalkFunctor_map_germ_apply W x hW (toSheafify (J X) F) b).symm.trans hw
  obtain ⟨V,hV,f,g,eq⟩ := (germs F).germ_eq x hW hx _ _ he
  exact ⟨V,hV,leOfHom g,cut F (leOfHom f) b,(cut_local F _ _).trans eq⟩

theorem local_zero (a : sectionAt F U) :
    toLocal F U a = 0 ↔ ∀ x ∈ U, ∃ V : Opens X, ∃ _ : x ∈ V, ∃ h : V ≤ U, cut F h a = 0 := by
  constructor
  · intro h x hx
    have e : F.germ U x hx a = F.germ U x hx 0 :=
      (same F _ _).mp (by simp only [h,map_zero])
    obtain ⟨V,hV,f,g,eq⟩ := F.germ_eq x hx hx _ _ e
    exact ⟨V,hV,leOfHom f,eq.trans (map_zero _)⟩
  · intro h
    rw [← map_zero (toLocal F U).hom]
    apply section_ext ((sheafify X).obj F)
    intro x hx
    obtain ⟨V,hV,i,he⟩ := h x hx
    exact (same F _ _).mpr (F.germ_ext V hV (homOfLE i) (homOfLE i)
      (he.trans (map_zero _).symm))

end SharpPeriods.RelativeBetti.Image
