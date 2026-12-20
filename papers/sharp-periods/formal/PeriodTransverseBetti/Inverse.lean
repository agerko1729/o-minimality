module

public import Mathlib.Topology.Sheaves.Functors
public import PeriodTransverseBetti.Coordinates

@[expose] public section

/-!
# Exactness of topological inverse image and detection along a subspace
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Inverse image at the stalks of sheaves of complex vector spaces
-/

section n0back

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical
open TopCat.Presheaf (stalkFunctor)
open RelativeBetti.Image (inc sheafify J)
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
abbrev ps := TopCat.Presheaf.pullback Mod f
abbrev back := TopCat.Sheaf.pullback Mod f
abbrev over_ := DerivedImage.push f
abbrev stalk {X : TopCat.{0}} (x : X) := TopCat.Sheaf.forget Mod X ⋙ stalkFunctor Mod x

variable (F : Sh Y)
def moved : Sh X := (sheafify X).obj ((ps f).obj F.obj)
def move : (back f).obj F ≅ moved f F := (TopCat.Sheaf.pullbackIso Mod f).app F

def send : F ⟶ (over_ f).obj (moved f F) := ObjectProperty.homMk
  ((TopCat.Presheaf.pullbackPushforwardAdjunction Mod f).unit.app F.obj ≫
    (TopCat.Presheaf.pushforward Mod f).map (toSheafify (J X) ((ps f).obj F.obj)))

def transfer (x : X) : (stalk (f x)).obj F ≅ (stalk x).obj (moved f F) := by
  have t := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x Mod ((ps f).obj F.obj)
  exact TopCat.Presheaf.stalkPullbackIso Mod f F.obj x ≪≫ @asIso _ _ _ _ _ t

theorem sent (x : X) (U : Opens Y) (h : f x ∈ U) (v : F.obj.obj (op U)) :
    (transfer f F x).hom (F.presheaf.germ U (f x) h v) =
    (moved f F).presheaf.germ ((Opens.map f).obj U) x h ((send f F).hom.app (op U) v) := by
  let a := toSheafify (J X) ((ps f).obj F.obj)
  have e := ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkPullbackHom Mod f F.obj x U h) v
  exact (congrArg ((stalkFunctor Mod x).map a) e).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply ((Opens.map f).obj U) x h a _)

variable {F} {G : Sh Y} (a : F ⟶ G)
def moving : moved f F ⟶ moved f G := (sheafify X).map ((ps f).map a.hom)

theorem square : send f F ≫ (over_ f).map (moving f a) = a ≫ send f G := by
  let b := TopCat.Presheaf.pushforward Mod f
  let t := (TopCat.Presheaf.pullbackPushforwardAdjunction Mod f).unit
  apply ObjectProperty.hom_ext
  change (t.app _ ≫ b.map (toSheafify (J X) _)) ≫ b.map (sheafifyMap _ ((ps f).map a.hom)) =
    a.hom ≫ t.app _ ≫ b.map (toSheafify (J X) _)
  rw [Category.assoc,←b.map_comp,←toSheafify_naturality,b.map_comp,←Category.assoc,←Category.assoc]
  exact congrArg (· ≫ b.map (toSheafify (J X) _)) (t.naturality a.hom).symm

theorem natural (x : X) :
    (transfer f F x).hom ≫ (stalk x).map (moving f a) = (stalk (f x)).map a ≫ (transfer f G x).hom := by
  ext z
  obtain ⟨U,h,w,rfl⟩ := F.presheaf.exists_germ_eq z
  change (stalkFunctor Mod x).map (moving f a).hom ((transfer f F x).hom (F.presheaf.germ U (f x) h w)) =
    (transfer f G x).hom ((stalkFunctor Mod (f x)).map a.hom (F.presheaf.germ U (f x) h w))
  erw [sent,TopCat.Presheaf.stalkFunctor_map_germ_apply,TopCat.Presheaf.stalkFunctor_map_germ_apply,sent]
  exact congrArg ((moved f G).presheaf.germ ((Opens.map f).obj U) x h)
    (ConcreteCategory.congr_hom (congrArg (fun j => j.hom.app (op U)) (square f a)) w)

end n0back

/-!
## Exactness of topological inverse image and detection along a subspace
-/

section n0exact

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical
open TopCat.Presheaf (stalkFunctor)
open RelativeBetti.Image (inc sheafify J)
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
variable {F G : Sh Y} (a : F ⟶ G)
def fiber (x : X) (A : Sh Y) : (stalk (f x)).obj A ≅ (stalk x).obj ((back f).obj A) :=
  transfer f A x ≪≫ (stalk x).mapIso (move f A).symm

theorem fiber_map (x : X) :
    (fiber f x F).hom ≫ (stalk x).map ((back f).map a) = (stalk (f x)).map a ≫ (fiber f x G).hom := by
  have he : (move f F).inv ≫ (back f).map a = moving f a ≫ (move f G).inv :=
    ((TopCat.Sheaf.pullbackIso Mod f).inv.naturality a).symm
  change ((transfer f F x).hom ≫ (stalk x).map (move f F).inv) ≫ _ = _
  rw [Category.assoc,←Functor.map_comp,he,Functor.map_comp,←Category.assoc,natural,Category.assoc]
  rfl

theorem back_iso (h : ∀x : X,IsIso ((stalk (f x)).map a)) : IsIso ((back f).map a) :=
  (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr fun x => by
    let _ := h x
    change IsIso ((stalk x).map ((back f).map a))
    exact IsIso.of_isIso_fac_left (fiber_map f a x)

theorem back_mono [Mono a] : Mono ((back f).map a) := by
  have t : ∀x : X,Mono ((stalkFunctor Mod x).map ((back f).map a).hom) := by
    intro x
    have e : (stalk x).map ((back f).map a) =
        (fiber f x F).inv ≫ (stalk (f x)).map a ≫ (fiber f x G).hom := by
      rw [←fiber_map,Iso.inv_hom_id_assoc]
    change Mono ((stalk x).map ((back f).map a))
    rw [e]
    infer_instance
  exact TopCat.Presheaf.mono_of_stalk_mono _

instance : (back f).Additive := by
  have _ := preservesBinaryBiproducts_of_preservesBinaryCoproducts (back f)
  exact (back f).additive_of_preservesBinaryBiproducts

instance : PreservesFiniteLimits (back f) := by
  have h : (back f).PreservesHomology := by
    apply ((back f).exact_tfae.out 3 1).mpr
    intro S h
    have t := ((back f).preservesFiniteColimits_tfae.out 4 1).mp
      (inferInstance : PreservesFiniteColimits (back f))
    have := h.mono_f
    exact ShortComplex.ShortExact.mk' (t S h).left (back_mono f S.f) (t S h).right
  exact (back f).preservesFiniteLimits_of_preservesHomology

end n0exact

end
end SharpPeriods.TransverseBetti
