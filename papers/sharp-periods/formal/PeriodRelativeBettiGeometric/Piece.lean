module

public import PeriodRelativeBettiGeometric.Smooth

@[expose] public section

/-!
# Peeling one smooth affine immersed piece from a closed subset
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

structure Piece (S : Schemes.Space) where
  space : Schemes.Space
  [affine : IsAffine space.left]
  [smooth : Smooth space.hom]
  enter : space ⟶ S
  [immersed : IsImmersion enter.left]
  nonempty : (range enter.left).Nonempty

attribute [instance] Piece.affine Piece.smooth Piece.immersed

variable {S X Y : Schemes.Space}

def Piece.support (P : Piece S) := range P.enter.left

theorem Piece.locallyClosed (P : Piece S) : IsLocallyClosed P.support := P.enter.left.isLocallyClosed_range

theorem range_comp_left (g : X ⟶ Y) (f : Y ⟶ S) :
    range (g ≫ f).left = f.left '' range g.left := range_comp f.left g.left

variable [LocallyOfFiniteType S.hom] {W U : Set S.left}

/-- A nonempty relatively open subset of a closed set contains the
image of a smooth affine scheme, open in that closed set. -/
theorem peel (hw : IsClosed W) (hu : IsOpen U) (hn : (U ∩ W).Nonempty) :
    ∃ P : Piece S, P.support ⊆ U ∩ W ∧ IsClosed (W \ P.support) := by
  obtain ⟨x,hx,hx'⟩ := hn
  let D := Schemes.Chart.above x
  let T : Set (PrimeSpectrum D.ring) := D.enter.left ⁻¹' W
  let I := PrimeSpectrum.vanishingIdeal T
  let Y := Schemes.affine (D.ring ⧸ I)
  let c := Schemes.cut I
  let _ : IsClosedImmersion c.left := closed_cut I
  let f : Y ⟶ S := c ≫ D.enter
  let _ : IsImmersion f.left := inferInstanceAs (IsImmersion (c.left ≫ D.enter.left))
  let _ : AlgebraicGeometry.IsReduced Y.left := cut_reduced T
  let _ : LocallyOfFiniteType Y.hom := f.w ▸ inferInstanceAs (LocallyOfFiniteType (f.left ≫ S.hom))
  have he : range f.left = W ∩ D.support := by
    rw [show f = c ≫ D.enter from rfl,range_comp_left,
      show range c.left = D.enter.left ⁻¹' W from cut_range (hw.preimage D.enter.left.continuous),
      image_preimage_eq_inter_range]
    rfl
  obtain ⟨y,hy⟩ := he.superset ⟨hx',Schemes.Chart.above_mem x⟩
  obtain ⟨A,ha,hA,hs⟩ := smooth_chart (hu.preimage f.left.continuous) ⟨y,show f.left y ∈ U by rwa [hy]⟩
  let g := A.enter ≫ f
  have hg : range g.left = f.left '' A.support := range_comp_left A.enter f
  let P : Piece S := {
    space := Schemes.affine A.ring, smooth := hs, enter := g,
    immersed := inferInstanceAs (IsImmersion (A.enter.left ≫ f.left)),
    nonempty := hg.symm ▸ ha.image f.left }
  refine ⟨P,?_,?_⟩
  · rintro z hz
    obtain ⟨w,hw',rfl⟩ := hg.subset hz
    exact ⟨hA hw',(he.subset ⟨w,rfl⟩).1⟩
  obtain ⟨V,hV,hv⟩ := f.left.isEmbedding.isInducing.isOpen_iff.mp A.support_open
  have eq : W \ P.support = W ∩ (V ∩ D.support)ᶜ := by
    rw [show P.support = _ from hg,← hv,image_preimage_eq_inter_range,he]
    ext z
    simp only [mem_sdiff,mem_inter_iff,mem_compl_iff]
    tauto
  rw [eq]
  exact hw.inter (hV.inter D.support_open).isClosed_compl

end SharpPeriods.RelativeBetti.Geometric
