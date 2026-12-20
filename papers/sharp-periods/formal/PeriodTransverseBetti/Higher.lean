module

public import PeriodTransverseBetti.Inverse

@[expose] public section

/-!
# Section cohomology and the direct image to a point
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Computing higher direct images by any flasque resolution
-/

section n0derived

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
abbrev Higher (f : X ⟶ Y) (n : ℕ) : Sh X ⥤ Sh Y :=
  DerivedCategory.Plus.singleFunctor (Sh X) 0 ⋙ R f ⋙ cohomology Y n

variable (f : X ⟶ Y) (F : Sh X) (K : CochainComplex (Sh X) ℕ)
  (u : (atNatZero X).obj F ⟶ K) (hu : QuasiIso u) (hs : ∀ n,TopCat.Sheaf.IsFlasque (K.X n))

def singleDerived : (DerivedCategory.Plus.singleFunctor (Sh X) 0).obj F ≅
    (Q X).obj (positive ((atNatZero X).obj F)) := by
  let e := (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat F 0 0 rfl).symm
  exact toPlus (K := single F) (L := positive ((atNatZero X).obj F)) (DerivedCategory.Q.mapIso e)

def computes :
    (R f).obj ((DerivedCategory.Plus.singleFunctor (Sh X) 0).obj F) ≅
    (Q Y).obj (positive ((onNat f).obj K)) :=
  (R f).mapIso (singleDerived F ≪≫ positiveQuasi u (ha := hu)) ≪≫
    (DerivedImage.computes f (positive K) (positive_flasque K hs)).symm ≪≫
    toPlus (K := (raw f).obj (positive K)) (L := positive ((onNat f).obj K))
      (DerivedCategory.Q.mapIso (pushPositive f K))

def higher (n : ℕ) : (Higher f n).obj F ≅ ((onNat f).obj K).homology n :=
  (cohomology Y n).mapIso (computes f F K u hu hs) ≪≫ positiveCohomology _ n

end n0derived

/-!
## Section cohomology and the direct image to a point
-/

section n0total

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open RelativeBetti.Image (sections)
abbrev Point := TopCat.of Unit
abbrev end_ (X : TopCat.{0}) : X ⟶ Point := TopCat.ofHom (ContinuousMap.const X ())
abbrev global (U : Opens X) : Sh X ⥤ Mod := RelativeBetti.Image.inc X ⋙ sections U
instance (U : Opens X) : (global U).Additive where
  map_add := rfl
abbrev evaluated (U : Opens X) := (global U).mapHomologicalComplex (.up ℕ)
abbrev H (X : TopCat.{0}) (n : ℕ) := Higher (end_ X) n ⋙ stalk (X := Point) ()

def pointIso (A : Sh Point) : (global ⊤).obj A ≅ (stalk (X := Point) ()).obj A := by
  let f := A.presheaf.germ ⊤ () trivial
  have top {V : Opens Point} (h : () ∈ V) : V = ⊤ := top_unique (fun x _ => by cases x;exact h)
  have ht : Bijective f := by
    constructor
    · intro v w hw
      obtain ⟨V,hv,i,j,h⟩ := A.presheaf.germ_eq () (show () ∈ (⊤ : Opens Point) from trivial) (show () ∈ (⊤ : Opens Point) from trivial) _ _ hw
      have e := top hv
      subst V
      have hi : i=𝟙 _ := Subsingleton.elim _ _
      have hj : j=𝟙 _ := Subsingleton.elim _ _
      erw [hi,hj,op_id,A.presheaf.map_id,ConcreteCategory.id_apply,ConcreteCategory.id_apply] at h
      exact h
    intro w
    obtain ⟨V,hv,v,rfl⟩ := A.presheaf.exists_germ_eq w
    have e := top hv
    subst V
    exact ⟨v,rfl⟩
  exact @asIso _ _ _ _ f ((ConcreteCategory.isIso_iff_bijective f).mpr ht)

def evalPoint (K : CochainComplex (Sh X) ℕ) :
    (evaluated ⊤).obj K ≅ ((stalk (X := Point) ()).mapHomologicalComplex (.up ℕ)).obj ((onNat (end_ X)).obj K) :=
  HomologicalComplex.Hom.isoOfComponents (fun i => pointIso ((push (end_ X)).obj (K.X i)))
    (fun i j _ => by
      ext v
      exact TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ () trivial ((push (end_ X)).map (K.d i j)).hom v)

variable (A : Sh X) (K : CochainComplex (Sh X) ℕ) (u : (atNatZero X).obj A ⟶ K)
  (hu : QuasiIso u) (hs : ∀ n,TopCat.Sheaf.IsFlasque (K.X n))

def globalIso (n : ℕ) : ((evaluated ⊤).obj K).homology n ≅ (H X n).obj A :=
  (HomologicalComplex.homologyFunctor Mod (.up ℕ) n).mapIso (evalPoint K) ≪≫
    (((onNat (end_ X)).obj K).sc n).mapHomologyIso (stalk (X := Point) ()) ≪≫
    (stalk (X := Point) ()).mapIso (higher (end_ X) A K u hu hs n).symm

end n0total

end
end SharpPeriods.TransverseBetti
