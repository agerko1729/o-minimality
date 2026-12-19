module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Complex points as morphisms of Mathlib schemes over Spec ℂ
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

abbrev Ground := Spec (CommRingCat.of ℂ)

/-- A Mathlib scheme with its structure morphism to Spec ℂ. -/
abbrev Space := Over Ground

variable (R : Type) [CommRing R] [Algebra ℂ R]

abbrev affine : Space := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))

/-- A complex point is a morphism of schemes over the base. -/
abbrev Point (X : Space) := affine ℂ ⟶ X

abbrev Character := R →ₐ[ℂ] ℂ

variable {R} {S : Type} [CommRing S] [Algebra ℂ S]

def specMap (f : S →ₐ[ℂ] R) : affine R ⟶ affine S := Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact f.commutes r)

@[simp] theorem spec_left (f : S →ₐ[ℂ] R) : (specMap f).left = Spec.map (CommRingCat.ofHom f.toRingHom) := rfl

theorem spec_inj : Function.Injective (specMap : (S →ₐ[ℂ] R) → _) := by
  intro f g h
  have he := Spec.map_injective (congrArg Over.Hom.left h)
  exact AlgHom.ext (fun x => congrArg (fun u : CommRingCat.of S ⟶ CommRingCat.of R => u x) he)

@[simp] theorem spec_id : specMap (AlgHom.id ℂ R) = 𝟙 (affine R) := by
  apply Over.OverMorphism.ext
  exact Spec.map_id _

@[simp] theorem spec_comp {T : Type} [CommRing T] [Algebra ℂ T] (f : S →ₐ[ℂ] R) (g : T →ₐ[ℂ] S) :
    specMap (f.comp g) = specMap f ≫ specMap g := by
  apply Over.OverMorphism.ext
  exact Spec.map_comp (CommRingCat.ofHom g.toRingHom) (CommRingCat.ofHom f.toRingHom)

def algebraMapOf (f : affine R ⟶ affine S) : S →ₐ[ℂ] R where
  toRingHom := (Spec.preimage f.left).hom
  commutes' x := by
    have hh : Spec.map (Spec.preimage f.left) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) :=
      (congrArg (fun z : (affine R).left ⟶ (affine S).left => z ≫ (affine S).hom)
        (Spec.map_preimage f.left)).trans f.w
    rw [← Spec.map_comp] at hh
    exact congrArg (fun u : CommRingCat.of ℂ ⟶ CommRingCat.of R => u x) (Spec.map_injective hh)

@[simp] theorem spec_recover (f : affine R ⟶ affine S) : specMap (algebraMapOf f) = f :=
  Over.OverMorphism.ext (Spec.map_preimage f.left)

def affineEquiv : (S →ₐ[ℂ] R) ≃ (affine R ⟶ affine S) where
  toFun := specMap
  invFun := algebraMapOf
  left_inv _ := spec_inj (spec_recover _)
  right_inv := spec_recover
end SharpPeriods.Schemes
