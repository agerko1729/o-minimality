module

public import PeriodSchemes.FiberMap

@[expose] public section

/-!
# Constant maps and the universal fiber property
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {X Y S T : Space}

def constant (Z : Space) (w : Point T) : Z ⟶ T :=
  Over.homMk (Z.hom ≫ w.left) (by rw [Category.assoc,to_base,Category.comp_id])

@[simp] theorem into_constant (v : Y ⟶ X) (w : Point T) :
    v ≫ constant X w = constant Y w := by
  apply Over.OverMorphism.ext
  change v.left ≫ X.hom ≫ w.left = _
  rw [← Category.assoc,v.w]
  rfl

@[simp] theorem from_constant (w : Point T) (u : T ⟶ S) :
    constant X w ≫ u = constant X (along u w) :=
  Over.OverMorphism.ext (Category.assoc _ _ _)

theorem fiber_constant (p : X ⟶ S) (s : Point S) :
    inclusion p s ≫ p = constant (fiber p s) s := Over.OverMorphism.ext (inclusion_fac _ _)

theorem fiber_ext (p : X ⟶ S) (s : Point S) {a b : Y ⟶ fiber p s}
    (h : a ≫ inclusion p s = b ≫ inclusion p s) : a = b := by
  apply Over.OverMorphism.ext
  exact CategoryTheory.Limits.pullback.hom_ext (congrArg Over.Hom.left h) (a.w.trans b.w.symm)

def toFiber (p : X ⟶ S) (s : Point S) (u : Y ⟶ X) (h : u ≫ p = constant Y s) :=
  fiberLift p s u (congrArg Over.Hom.left h)

@[simp] theorem toFiber_fac (p : X ⟶ S) (s : Point S) (u : Y ⟶ X) (h : u ≫ p = constant Y s) :
    toFiber p s u h ≫ inclusion p s = u := fiberLift_fac _ _ _ _
end SharpPeriods.Schemes
