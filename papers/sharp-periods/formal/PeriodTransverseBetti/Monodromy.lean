module

public import PeriodTransverseBetti.Unit

@[expose] public section

/-!
# Deck translations act trivially after derived restriction
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Transport of resolutions by homeomorphisms
-/

section n0equiv

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable (e : X ≅ Y)
def undo : push e.hom ⋙ push e.inv ≅ 𝟭 (Sh X) := by
  change push (e.hom ≫ e.inv) ≅ 𝟭 (Sh X)
  rw [e.hom_inv_id]
  exact Iso.refl _
instance : (push e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (push e.inv) (undo e).symm (undo e.symm)

variable {B : Sh X} (I : InjectiveResolution B)
abbrev pushUnit := ((HomologicalComplex.singleMapHomologicalComplex (push e.hom) (.up ℕ) 0).app B).inv ≫
   (onNat e.hom).map I.ι

def rotate : InjectiveResolution ((push e.hom).obj B) where
  cocomplex := (onNat e.hom).obj I.cocomplex
  injective n := (TopCat.Sheaf.pullbackPushforwardAdjunction Mod e.hom).map_injective _ (I.injective n)
  ι := pushUnit e I
  quasiIso := by
    have _ : QuasiIso ((onNat e.hom).map I.ι) := RelativeBetti.Image.exact_quasi _ _ I.quasiIso
    unfold pushUnit
    infer_instance

end n0equiv

/-!
## The logarithm translations on the resolution
-/

section n0steps

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable {Z : TopCat.{0}} (g : Y → ℂ) (i : Z ⟶ Y) (A : Sh Y)
variable (c : ℂ) (hc : Complex.exp c = 1)
abbrev step : total g ≅ total g := TopCat.isoOfHomeo (deck g c hc)
abbrev B := moved (normal g) A
def monodromy : B g A ⟶ (push (step g c hc).hom).obj (B g A) :=
  mate (normal g) (send (normal g) A)
theorem fixes : send (normal g) A ≫ (push (normal g)).map (monodromy g A c hc) =
    send (normal g) A :=
  factors (normal g) (B := (push (step g c hc).hom).obj (B g A)) (send (normal g) A)

abbrev lift := InjectiveResolution.desc (monodromy g A c hc)
  (rotate (step g c hc) (resolution g A)) (resolution g A)
abbrev pushed := (onNat (normal g)).obj (complex g A)
def acts : pushed g A ⟶ pushed g A :=
  let v := (onNat (normal g)).map (lift g A c hc)
  v
abbrev arrow := enter (normal g) A (complex g A) (resolution g A).ι

theorem commutes : arrow g A ≫ acts g A c hc = arrow g A := by
  let f := normal g
  let I := resolution g A
  let J := rotate (step g c hc) I
  let t := monodromy g A c hc
  have he := InjectiveResolution.desc_commutes_zero t J I
  ext : 1
  change (send f A ≫ (push f).map (I.ι.f 0)) ≫ (push f).map ((lift g A c hc).f 0) =
      send f A ≫ (push f).map (I.ι.f 0)
  have hj := ((push f).map_comp (I.ι.f 0) ((lift g A c hc).f 0)).symm.trans
    ((congrArg (push f).map he).trans ((push f).map_comp t (J.ι.f 0)))
  exact (Category.assoc _ _ _).trans ((congrArg (send f A ≫ ·) hj).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (push f).map (J.ι.f 0)) (fixes g A c hc))))

end n0steps

/-!
## Deck translations act trivially after derived restriction
-/

section n0trivial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable {Z : TopCat.{0}} (g : Y → ℂ) (i : Z ⟶ Y) (A : Sh Y)
variable (c : ℂ) (hc : Complex.exp c = 1)
open HomologicalComplex

def localModel := (DerivedImage.positive ((run (back i)).obj (pushed g A))).obj

def model : (nearby g i).obj A ≅ DerivedCategory.Q.obj (localModel g i A) :=
  realization g i A ≪≫ (DerivedCategory.Plus.QCompιIso _).app
    (DerivedImage.positive ((run (back i)).obj (pushed g A)))

abbrev turn := (run (back i)).map (acts g A c hc)

def translation : (nearby g i).obj A ⟶ (nearby g i).obj A :=
  (model g i A).hom ≫ DerivedCategory.Q.map (extendMap (turn g i A c hc) ComplexShape.embeddingUpNat) ≫
    (model g i A).inv

theorem identity {K L : CochainComplex (Sh Z) ℕ} (u : K ⟶ L) (v : L ⟶ L)
    (hu : QuasiIso u) (he : u ≫ v = u) :
    DerivedCategory.Q.map (extendMap v ComplexShape.embeddingUpNat) = 𝟙 _ := by
  let E := ComplexShape.embeddingUpNat
  have _ : IsIso (DerivedCategory.Q.map (extendMap u E)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((quasiIso_extendMap_iff u _).mpr hu)
  apply (cancel_epi (DerivedCategory.Q.map (extendMap u E))).mp
  rw [Category.comp_id,←Functor.map_comp,←extendMap_comp,he]

theorem deck_identity (t : SmoothAlong g i) (h : Local i A) : translation g i A c hc = 𝟙 _ := by
  let u := TransverseBetti.map g i A (complex g A) (resolution g A).ι
  have hu : QuasiIso u := quasi g i A t h _ _ (resolution g A).quasiIso (flasque g A)
  have he : u ≫ turn g i A c hc = u := by
    unfold u TransverseBetti.map turn
    rw [Category.assoc,←Functor.map_comp,show enter _ _ _ _ ≫ _ = _ from commutes g A c hc]
  let b := model g i A
  refine (congrArg (fun s => b.hom ≫ s ≫ b.inv) (identity u _ hu he)).trans ?_
  exact (congrArg (b.hom ≫ ·) (Category.id_comp b.inv)).trans b.hom_inv_id

end n0trivial

end
end SharpPeriods.TransverseBetti
