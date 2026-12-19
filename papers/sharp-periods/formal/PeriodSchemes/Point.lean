module

public import PeriodSchemes.Ground

@[expose] public section

/-!
# Closed points, functoriality and factorization through open immersions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {X Y Z : Space}

def origin (x : Point X) : X.left := x.left (IsLocalRing.closedPoint ℂ)

def along (f : X ⟶ Y) (x : Point X) : Point Y := x ≫ f

@[simp] theorem origin_along (f : X ⟶ Y) (x : Point X) : origin (along f x) = f.left (origin x) := rfl

theorem along_comp (f : X ⟶ Y) (g : Y ⟶ Z) : along (f ≫ g) = along g ∘ along f :=
  funext (fun x => (Category.assoc x f g).symm)

theorem along_inj (f : X ⟶ Y) [Mono f.left] : Function.Injective (along f) := by
  intro x y h
  apply Over.OverMorphism.ext
  exact (cancel_mono f.left).mp (congrArg (fun t : Point Y => t.left) h)

theorem to_base (x : Point X) : x.left ≫ X.hom = 𝟙 Ground := by
  rw [x.w]
  exact Spec.map_id _

def sections (X : Space) : Point X ≃ {x : Ground ⟶ X.left // x ≫ X.hom = 𝟙 Ground} where
  toFun x := ⟨x.left,to_base x⟩
  invFun x := Over.homMk x.1 (x.2.trans (Spec.map_id _).symm)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

def closedPoints (X : Space) [LocallyOfFiniteType X.hom] :=
  (sections X).trans (pointEquivClosedPoint X.hom)

theorem origin_injective [LocallyOfFiniteType X.hom] : Function.Injective (origin : Point X → X.left) :=
  Subtype.val_injective.comp (closedPoints X).injective

def lift (f : Y ⟶ Z) [IsOpenImmersion f.left] (g : X ⟶ Z)
    (h : range g.left ⊆ range f.left) : X ⟶ Y :=
  Over.homMk (IsOpenImmersion.lift f.left g.left h) (by
    rw [← f.w,← Category.assoc,IsOpenImmersion.lift_fac,g.w])

@[simp] theorem lift_fac (f : Y ⟶ Z) [IsOpenImmersion f.left] (g : X ⟶ Z)
    (h : range g.left ⊆ range f.left) : lift f g h ≫ f = g :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

theorem origin_mem (f : X ⟶ Y) [IsOpenImmersion f.left] (x : Point Y) :
    x ∈ range (along f) ↔ origin x ∈ range f.left := by
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨origin y,rfl⟩
  intro h
  have he : range x.left ⊆ range f.left := by
    rintro _ ⟨u,rfl⟩
    have hu : u = IsLocalRing.closedPoint ℂ := @Subsingleton.elim Ground _ _ _
    rw [hu]
    exact h
  exact ⟨lift f x he,lift_fac f x he⟩
end SharpPeriods.Schemes
