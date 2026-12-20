module

public import PeriodHypercover.Truncated
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

/-!
# Fiber products of finite-type schemes and their complex points
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes


structure FiniteSpace where
  obj : Schemes.Space
  [finite : LocallyOfFiniteType obj.hom]
  [compact : CompactSpace obj.left]

attribute [instance] FiniteSpace.finite FiniteSpace.compact

namespace FiniteSpace
open Schemes

variable {X Y Z : FiniteSpace}

theorem bounded (f : X.obj ⟶ Y.obj) : QuasiCompact f.left := by
  have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
  have : AlgebraicGeometry.IsNoetherian X.obj.left := ⟨⟩
  infer_instance

theorem finite_map (f : X.obj ⟶ Y.obj) : LocallyOfFiniteType f.left := by
  have : LocallyOfFiniteType (f.left ≫ Y.obj.hom) := by rw [f.w]; infer_instance
  exact locallyOfFiniteType_of_comp _ Y.obj.hom

def fiber (f : X.obj ⟶ Z.obj) (g : Y.obj ⟶ Z.obj) : FiniteSpace where
  obj := pull f g
  finite := by
    have := finite_map f
    change LocallyOfFiniteType (pullback.snd f.left g.left ≫ Y.obj.hom)
    infer_instance
  compact := by
    have := bounded f
    exact QuasiCompact.compactSpace_of_compactSpace (pr₂ f g).left

theorem initial {W : Type} [TopologicalSpace W] {U V T : Space} (f : U ⟶ T) (g : V ⟶ T)
    (z : W → Point (pull f g)) (h : Continuous (along (pr₁ f g) ∘ z))
    (k : Continuous (along (pr₂ f g) ∘ z)) : Continuous z :=
  (pullHomeo f g).isInducing.continuous_iff.mpr ((h.prodMk k).subtype_mk _)

def unit : FiniteSpace where
  obj := Over.mk (𝟙 Ground)
  finite := inferInstanceAs (LocallyOfFiniteType (𝟙 Ground))
  compact := inferInstanceAs (CompactSpace Ground)

def endMap (A : Space) : A ⟶ unit.obj := Over.homMk A.hom (Category.comp_id _)

instance (A : Space) : Subsingleton (A ⟶ unit.obj) where
  allEq f g := Over.OverMorphism.ext (by
    let a : A.left ⟶ Ground := f.left
    let b : A.left ⟶ Ground := g.left
    exact (Category.comp_id a).symm.trans ((f.w.trans g.w.symm).trans (Category.comp_id b)))

abbrev product (X Y : FiniteSpace) := fiber (Z := unit) (endMap X.obj) (endMap Y.obj)

end FiniteSpace

end SharpPeriods.Hypercover
