module

public import PeriodSchemes.Fiber

@[expose] public section

/-!
# The closed relative subspace in the scheme-theoretic fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {X Y Z : Space} (p : X ⟶ Z) (s : Point Z)

theorem inclusion_fac : (inclusion p s).left ≫ p.left = (fiber p s).hom ≫ s.left :=
  pullback.condition

def fiberLift (u : Y ⟶ X) (h : u.left ≫ p.left = Y.hom ≫ s.left) : Y ⟶ fiber p s :=
  Over.homMk (pullback.lift u.left Y.hom h) (pullback.lift_snd _ _ _)

theorem fiberLift_fac (u : Y ⟶ X) (h : u.left ≫ p.left = Y.hom ≫ s.left) :
    fiberLift p s u h ≫ inclusion p s = u :=
  Over.OverMorphism.ext (pullback.lift_fst _ _ _)

variable (f : Y ⟶ X)

def fiberMap : fiber (f ≫ p) s ⟶ fiber p s :=
  fiberLift p s (inclusion (f ≫ p) s ≫ f)
    ((Category.assoc (inclusion (f ≫ p) s).left f.left p.left).trans (inclusion_fac _ _))

theorem fiberMap_fac : fiberMap p s f ≫ inclusion p s = inclusion (f ≫ p) s ≫ f :=
  fiberLift_fac _ _ _ _

variable [IsClosedImmersion s.left]

theorem fiber_mem (x : Point (fiber p s)) :
    x ∈ range (along (fiberMap p s f)) ↔ along (inclusion p s) x ∈ range (along f) := by
  have he (y : Point (fiber (f ≫ p) s)) :
      along (inclusion p s) (along (fiberMap p s f) y) = along f (along (inclusion (f ≫ p) s) y) := by
    unfold along
    rw [Category.assoc,fiberMap_fac,Category.assoc]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨_,(he y).symm⟩
  rintro ⟨y,hy⟩
  have hh : y ∈ range (along (inclusion (f ≫ p) s)) := by
    rw [fiber_range,along_comp]
    change along p (along f y) = s
    rw [hy]
    exact (fiber_range p s).subset (mem_range_self x)
  obtain ⟨z,rfl⟩ := hh
  exact ⟨z,along_inj (inclusion p s) ((he z).trans hy)⟩

instance [IsClosedImmersion f.left] : IsClosedImmersion (fiberMap p s f).left := by
  have h : IsClosedImmersion ((inclusion (f ≫ p) s).left ≫ f.left) := inferInstance
  have _ : IsClosedImmersion ((fiberMap p s f).left ≫ (inclusion p s).left) := by
    change IsClosedImmersion (fiberMap p s f ≫ inclusion p s).left
    rw [fiberMap_fac]
    exact h
  exact IsClosedImmersion.of_comp _ (inclusion p s).left
end SharpPeriods.Schemes
