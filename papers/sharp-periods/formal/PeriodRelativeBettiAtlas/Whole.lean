module

public import PeriodRelativeBettiSubmersion.Affine
public import PeriodRelativeBettiLadder.Diagram
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import PeriodHypercover.Pair

@[expose] public section

/-!
# Affine rings of the positive terms of a smooth resolution
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes

variable (Z : Space) [IsAffine Z.left]

instance : IsIso (whole Z).enter.left := by
  apply (isIso_iff_isOpenImmersion_and_surjective _).mpr
  refine ⟨inferInstance,⟨range_eq_univ.mp ?_⟩⟩
  exact Chart.support_open_eq ⊤ (isAffineOpen_top Z.left)

def wholeIso : affine (whole Z).ring ≅ Z :=
  Over.isoMk (asIso (whole Z).enter.left) (whole Z).enter.w

theorem whole_smooth [Smooth Z.hom] : Algebra.Smooth ℂ (whole Z).ring := by
  have h : Smooth ((whole Z).enter.left ≫ Z.hom) := inferInstance
  rw [(whole Z).enter.w] at h
  exact RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom
      (algebraMap ℂ (whole Z).ring))).mp h)

variable {N : ℕ} {X Y : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N)

theorem nice (c : Column) (h : c.index < N) :
    IsAffine ((ladder C.map).atCol c).left ∧ Smooth ((ladder C.map).atCol c).hom := by
  cases c with
  | a j => exact ⟨C.ambient.terms.affine _ (Nat.succ_pos j) h,C.ambient.terms.smooth _ (Nat.succ_pos j) h⟩
  | b j => exact ⟨C.marked.terms.affine _ (Nat.succ_pos j) h,C.marked.terms.smooth _ (Nat.succ_pos j) h⟩

instance (j : (shape N).Node) : IsAffine ((ladder C.map).term j).left := (nice C _ (slot_le N j)).1
instance (j : (shape N).Node) : Smooth ((ladder C.map).term j).hom := (nice C _ (slot_le N j)).2

end SharpPeriods.Hyperdescent.Pair
