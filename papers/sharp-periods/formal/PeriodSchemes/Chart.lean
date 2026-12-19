module

public import PeriodSchemes.Embedding
public import PeriodSchemes.Finite

@[expose] public section

/-!
# Affine open covers of schemes of finite type
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

instance affine_isAffine (R : Type) [CommRing R] [Algebra ℂ R] : IsAffine (affine R).left :=
  inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))

variable (X : Space)

/-- An affine open with its ring of coordinates over the ground field. -/
structure Chart where
  ring : CommRingCat
  [algebra : Algebra ℂ ring]
  enter : affine ring ⟶ X
  [opened : IsOpenImmersion enter.left]

attribute [instance] Chart.algebra Chart.opened

namespace Chart

variable {X}

def ofSpec (R : CommRingCat) (u : Spec R ⟶ X.left) [IsOpenImmersion u] : Chart X := by
  let h := Spec.preimage (u ≫ X.hom)
  letI : Algebra ℂ R := h.hom.toAlgebra
  exact {ring := R, enter := Over.homMk u (Spec.map_preimage (u ≫ X.hom)).symm,
         opened := ‹IsOpenImmersion u›}

def above (x : X.left) : Chart X :=
  @ofSpec X (X.left.affineOpenCover.X (X.left.affineCover.idx x))
    (X.left.affineCover.f (X.left.affineCover.idx x)) (X.left.affineCover.map_prop _)

def support (C : Chart X) := range C.enter.left

theorem above_mem (x : X.left) : x ∈ (above x).support := X.left.affineCover.covers x

variable (C : Chart X)

theorem support_open : IsOpen C.support := IsOpenImmersion.isOpen_range _

instance [LocallyOfFiniteType X.hom] : Algebra.FiniteType ℂ C.ring := by
  have h : LocallyOfFiniteType (C.enter.left ≫ X.hom) := inferInstance
  rw [C.enter.w] at h
  apply RingHom.finiteType_algebraMap.mp
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := CommRingCat.ofHom (algebraMap ℂ C.ring))).mp h

def map := applyAt C.enter

theorem embedding : Topology.IsOpenEmbedding C.map := chart_embedding _

theorem image : range C.map = origin ⁻¹' C.support := chart_image _

end Chart

structure Cover (m : ℕ) where
  chart : Fin m → Chart X
  covers : ∀ x : X.left, ∃ i, x ∈ (chart i).support

theorem exists_cover [CompactSpace X.left] : ∃ m, Nonempty (Cover X m) := by
  let C := Chart.above (X := X)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (C x).support)
    (fun x => (C x).support_open) (fun x _ => mem_iUnion.mpr ⟨x,Chart.above_mem x⟩)
  let e := Fintype.equivFin s
  refine ⟨_,⟨fun i => C (e.symm i).val,fun x => ?_⟩⟩
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨e ⟨y,hy⟩,by simpa using hm⟩
end SharpPeriods.Schemes
