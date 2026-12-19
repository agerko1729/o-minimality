module

public import PeriodSchemes.Coordinates

@[expose] public section

/-!
# Coordinates for the usual topology on complex characters
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

variable {R : Type} [CommRing R] [Algebra ℂ R] (E : AffineRings.Affine R)

abbrev Displayed := ↥(Cech.realSet (values E ⊥))

def display (x : Character R) : Displayed E :=
  ⟨E.store x,(values_real E ⊥).superset (E.store_mem bot_le)⟩

def unframe (x : Displayed E) : Character R := E.point ((values_real E ⊥).subset x.2)

@[simp] theorem store_unframe (x : Displayed E) : E.store (unframe E x) = x.val := E.store_point _

@[simp] theorem coords_unframe (x : Displayed E) : coords E (unframe E x) = Sphere.read x.val := by
  change _ = AffineRings.decode x.val
  rw [← store_unframe E x,AffineRings.Affine.store,AffineRings.decode_encode]
  rfl

def displayHomeo : Character R ≃ₜ Displayed E where
  toFun := display E
  invFun := unframe E
  left_inv x := E.injective (store_unframe E (display E x))
  right_inv x := Subtype.ext (store_unframe E x)
  continuous_toFun := by
    unfold display
    exact E.continuous_store.subtype_mk _
  continuous_invFun := by
    let e : Displayed E → E.locus ⊥ := fun x => ⟨x.val,(values_real E ⊥).subset x.2⟩
    have he : Continuous e := continuous_subtype_val.subtype_mk _
    change Continuous ((fun x : E.locus ⊥ => E.point x.2) ∘ e)
    exact (E.continuous_point ⊥).comp he
end SharpPeriods.Schemes
