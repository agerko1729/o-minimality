module

public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import PeriodRelativeBettiBaseChange.Exact

@[expose] public section

/-!
# Inverse image is exact for sheaves of modules over a fixed commutative ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace Modules
variable (R : Type) [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)
abbrev Mod := ModuleCat.{0} R
abbrev pre := TopCat.Presheaf.pullback (Mod R) f
abbrev back := TopCat.Sheaf.pullback (Mod R) f
abbrev ev {T : TopCat.{0}} (x : T) := TopCat.Presheaf.stalkFunctor (Mod R) x

theorem pre_map {P Q : TopCat.Presheaf (Mod R) Y} (a : P ⟶ Q) (x : X) :
    (TopCat.Presheaf.stalkPullbackIso _ f P x).hom ≫ (ev R x).map ((pre R f).map a) =
      (ev R (f x)).map a ≫ (TopCat.Presheaf.stalkPullbackIso _ f Q x).hom := by
  apply P.stalk_hom_ext
  intro U h
  change _ ≫ TopCat.Presheaf.stalkPullbackHom _ _ _ _ ≫ _ = _ ≫ _ ≫ TopCat.Presheaf.stalkPullbackHom _ _ _ _
  have he := NatTrans.congr_app ((TopCat.Presheaf.pullbackPushforwardAdjunction (Mod R) f).unit.naturality a) (op U)
  erw [← Category.assoc,TopCat.Presheaf.germ_stalkPullbackHom,Category.assoc,TopCat.Presheaf.stalkFunctor_map_germ,
    ← Category.assoc (P.germ _ _ _),TopCat.Presheaf.stalkFunctor_map_germ,Category.assoc (a.app (op U)),TopCat.Presheaf.germ_stalkPullbackHom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he.symm).trans (Category.assoc _ _ _))

private theorem across {C : Type*} [Category* C] {A B P Q : C} (v : A ≅ B) (w : P ≅ Q)
    (j : A ⟶ P) (k : B ⟶ Q) (h : v.hom ≫ k = j ≫ w.hom) (hm : Mono j) : Mono k := by
  rw [(Iso.eq_inv_comp _).mpr h]
  infer_instance

theorem pre_mono {P Q : TopCat.Presheaf (Mod R) Y} (a : P ⟶ Q) (x : X)
    (ha : Mono ((ev R (f x)).map a)) :
    Mono ((ev R x).map ((pre R f).map a)) := by
  exact across _ _ _ _ (pre_map R f a x) ha

theorem mono {P Q : TopCat.Sheaf (Mod R) Y} (a : P ⟶ Q) [Mono a] : Mono ((back R f).map a) := by
  let F := TopCat.Sheaf.forget (Mod R) Y ⋙ pre R f ⋙ presheafToSheaf (Rational.J X) (Mod R)
  let e : back R f ≅ F := TopCat.Sheaf.pullbackIso _ f
  have : Mono (F.map a) := by
    apply (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
    intro x
    let u := (pre R f).map a.hom
    let E := ev R x
    have : Mono (E.map u) := pre_mono R f a.hom x ((TopCat.Presheaf.mono_iff_stalk_mono _).mp inferInstance _)
    let t := toSheafify (Rational.J X) ((pre R f).obj P.obj)
    let s := toSheafify (Rational.J X) ((pre R f).obj Q.obj)
    have : IsIso (E.map t) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
    have : IsIso (E.map s) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso _ _ _
    have he : E.map t ≫ E.map (F.map a).hom = E.map u ≫ E.map s := by
      erw [← E.map_comp,← E.map_comp,toSheafify_naturality]
      rfl
    exact across (asIso (E.map t)) (asIso (E.map s)) _ _ he inferInstance
  exact across (e.symm.app P) (e.symm.app Q) _ _ (e.inv.naturality a).symm inferInstance

theorem additive : (back R f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (back R f)
  exact (back R f).additive_of_preservesBinaryBiproducts

theorem left_exact : PreservesFiniteLimits (back R f) := by
  let F := back R f
  have : F.Additive := additive R f
  have : F.PreservesHomology := by
    simp only [F.exact_tfae.out 3 1]
    intro S h
    have hh := (F.preservesFiniteColimits_tfae.out 4 1).mp (inferInstance : PreservesFiniteColimits F)
    refine ShortComplex.ShortExact.mk' (hh S h).left ?_ (hh S h).right
    have := h.2
    exact mono R f _
  exact F.preservesFiniteLimits_of_preservesHomology

end Modules

end SharpPeriods.RelativeBetti.BaseChange
