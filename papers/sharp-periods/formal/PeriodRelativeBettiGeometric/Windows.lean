module

public import PeriodRelativeBettiGeometric.Labels
public import PeriodSchemes.Near
public import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

/-!
# A finite affine cover above each fixed base chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry
open scoped Classical Schemes AffineRings

variable {X S : Schemes.Space} (p : X ⟶ S) (D : Schemes.Chart S)

structure Window where
  count : ℕ
  chart : Fin count → Schemes.Chart X
  covers : ∀ x, Schemes.along p x ∈ range D.map → ∃ i, x ∈ range (chart i).map
  ringMap : ∀ i, D.ring →ₐ[ℂ] (chart i).ring
  commutes : ∀ i x, Schemes.along p ((chart i).map x) = D.map (x.comp (ringMap i))

theorem noetherian (S : Schemes.Space) [LocallyOfFiniteType S.hom] [CompactSpace S.left] :
    TopologicalSpace.NoetherianSpace S.left := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian S.hom
  let _ : IsNoetherian S.left := ⟨⟩
  infer_instance

theorem windows [LocallyOfFiniteType X.hom] [CompactSpace X.left] : Nonempty (Window p D) := by
  let _ := noetherian X
  let W := Schemes.along p ⁻¹' range D.map
  choose C hC g hg using fun x : W => Schemes.near p D x.val x.property
  have hh : Schemes.origin '' W ⊆ ⋃ x, (C x).support := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,(C ⟨x,hx⟩).image.subset (hC ⟨x,hx⟩)⟩
  obtain ⟨T,hT⟩ := (TopologicalSpace.NoetherianSpace.isCompact _).elim_finite_subcover
    (fun x => (C x).support) (fun x => (C x).support_open) hh
  let e := Fintype.equivFin T
  let t (i) := (e.symm i).val
  refine ⟨⟨_,C ∘ t,?_,fun i => Schemes.algebraMapOf (g (t i)),?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hT (mem_image_of_mem _ hx))
    refine ⟨e ⟨y,hy⟩,?_⟩
    rw [show (C ∘ t) (e ⟨y,hy⟩) = C y by simp [t],(C y).image]
    exact he
  · intro i x
    change (Schemes.specMap x ≫ (C (t i)).enter) ≫ p =
      Schemes.specMap (x.comp (Schemes.algebraMapOf (g (t i)))) ≫ D.enter
    rw [Schemes.spec_comp,Schemes.spec_recover,Category.assoc,Category.assoc,hg]

end SharpPeriods.RelativeBetti.Geometric
