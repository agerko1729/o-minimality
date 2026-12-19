module

public import PeriodSchemes.Principal
public import PeriodAlgebraicPairs.Points

@[expose] public section

/-!
# The natural topology on complex points of arbitrary schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Topology

variable {R : Type} [CommRing R] [Algebra ℂ R] (d : R)

theorem isOpen_window : IsOpen (window d) :=
  isOpen_ne_fun (AffineRings.continuous_eval d) continuous_const

theorem continuous_extend : Continuous (extend d) := by
  refine (AffineRings.continuous_iff _).mpr (fun z => ?_)
  obtain ⟨k,r,h⟩ := fraction d z
  have hn (x : window d) : x.val d ^ k ≠ 0 := pow_ne_zero _ x.2
  have he (x : window d) : extend d x z = x.val r / x.val d ^ k := (eq_div_iff (hn x)).mpr (h x)
  simp_rw [he]
  exact ((AffineRings.continuous_eval r).comp continuous_subtype_val).div
    (((AffineRings.continuous_eval d).comp continuous_subtype_val).pow k) hn

/-- The final topology from the affine test schemes. On affine
schemes it is the usual pointwise topology on complex characters. -/
scoped instance topology (X : Space) : TopologicalSpace (Point X) where
  IsOpen W := ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : affine A ⟶ X), IsOpen (applyAt u ⁻¹' W)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h k _ _ _ u := (h _ u).inter (k _ u)
  isOpen_sUnion W h _ _ _ u := by
    rw [preimage_sUnion]
    exact isOpen_biUnion (fun w hw => h w hw _ u)

variable {X Y : Space}

theorem open_iff (W : Set (Point X)) : IsOpen W ↔
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : affine A ⟶ X), IsOpen (applyAt u ⁻¹' W) := Iff.rfl

theorem continuous_applyAt (u : affine R ⟶ X) : Continuous (applyAt u) :=
  continuous_def.mpr (fun _ hw => (open_iff _).mp hw R u)

theorem continuous_along (f : X ⟶ Y) : Continuous (along f) := by
  refine continuous_def.mpr (fun W hW => (open_iff _).mpr (fun A _ _ u => ?_))
  rw [show applyAt u ⁻¹' along f ⁻¹' W = applyAt (u ≫ f) ⁻¹' W by
    ext x
    exact congrArg (· ∈ W) (Category.assoc (specMap x) u f) |>.to_iff]
  exact hW.preimage (continuous_applyAt _)
end SharpPeriods.Schemes
