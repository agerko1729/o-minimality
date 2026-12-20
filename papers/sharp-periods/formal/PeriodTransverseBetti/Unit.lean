module

public import PeriodTransverseBetti.Image

@[expose] public section

/-!
# The specialization unit and the induced map on inverse-image stalks
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical
open TopCat.Presheaf (stalkFunctor)
open RelativeBetti.Image (inc sheafify J)
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
variable {A : Sh Y} {B : Sh X} (s : A ⟶ (over_ f).obj B)

def mate : moved f A ⟶ B :=
  ((sheafificationAdjunction (J X) Mod).homEquiv _ _).symm
    (((TopCat.Presheaf.pullbackPushforwardAdjunction Mod f).homEquiv _ _).symm s.hom)

theorem factors : send f A ≫ (over_ f).map (mate f s) = s := by
  let a := TopCat.Presheaf.pullbackPushforwardAdjunction Mod f
  let b := sheafificationAdjunction (J X) Mod
  let h := (a.homEquiv A.obj B.obj).symm s.hom
  let p := TopCat.Presheaf.pushforward Mod f
  have he : toSheafify (J X) ((ps f).obj A.obj) ≫ (mate f s).hom = h :=
    (b.homEquiv_unit _ _ _).symm.trans ((b.homEquiv _ _).apply_symm_apply h)
  apply ObjectProperty.hom_ext
  change (a.unit.app A.obj ≫ p.map (toSheafify _ _)) ≫ p.map (mate f s).hom = s.hom
  erw [Category.assoc,←p.map_comp,he]
  exact (a.homEquiv_unit _ _ _).symm.trans ((a.homEquiv _ _).apply_symm_apply s.hom)

def induced := (move f A).hom ≫ mate f s
def compareAt (x : X) : (stalk (f x)).obj A ⟶ (stalk x).obj B :=
  (transfer f A x).hom ≫ (stalk x).map (mate f s)

theorem compare_germ (x : X) (U : Opens Y) (h : f x∈U) (v : A.obj.obj (op U)) :
    compareAt f s x (A.presheaf.germ U (f x) h v) =
    B.presheaf.germ ((Opens.map f).obj U) x h (s.hom.app (op U) v) := by
  unfold compareAt
  erw [ConcreteCategory.comp_apply,sent]
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map f).obj U) x h (mate f s).hom ((send f A).hom.app (op U) v)
  exact e.trans (congrArg (B.presheaf.germ ((Opens.map f).obj U) x h)
    (ConcreteCategory.congr_hom (congrArg (fun j => j.hom.app (op U)) (factors f s)) v))

theorem compare_stalk (x : X) :
    (fiber f x A).hom ≫ (stalk x).map (induced f s) = compareAt f s x := by
  change ((transfer f A x).hom ≫ (stalk x).map (move f A).inv) ≫ _ = _
  rw [Category.assoc,←Functor.map_comp,induced,Iso.inv_hom_id_assoc]
  rfl

theorem induced_iso (h : ∀x,IsIso (compareAt f s x)) : IsIso (induced f s) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro x
  change IsIso ((stalk x).map (induced f s))
  exact IsIso.of_isIso_fac_left (hh := h x) (compare_stalk f s x)

end
end SharpPeriods.TransverseBetti
