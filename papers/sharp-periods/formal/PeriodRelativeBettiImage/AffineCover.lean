module

public import PeriodRelativeBettiImage.Extend
public import PeriodRelativeBettiImage.Algebraic

@[expose] public section

/-!
# Analytic open covers of finite type schemes by regular second countable charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open scoped Classical Schemes AffineRings

theorem regular_open {X : TopCat.{0}} (Z : Set X) (U : Opens X)
    [RegularSpace U] [SecondCountableTopology U] : Liftable Z U := by
  intro V h n
  let j := IsEmbedding.inclusion (show (V : Set X) ⊆ U from h)
  let _ : RegularSpace V := j.isInducing.regularSpace
  let _ : SecondCountableTopology V := j.secondCountableTopology
  exact regular_onto Z n V (isLindelof_iff_lindelofSpace.mpr (inferInstanceAs (LindelofSpace V)))

variable {X : Schemes.Space} [LocallyOfFiniteType X.hom]

def domain (A : Schemes.Chart X) : Opens (space X) :=
  ⟨range A.map,A.embedding.isOpen_range⟩

theorem affine_open (A : Schemes.Chart X) (Z : Set (space X)) : Liftable Z (domain A) := by
  let E := AffineRings.affine A.ring
  have h : AffineRings.V (⊥ : Ideal A.ring) = univ := eq_univ_of_forall fun z =>
    show ⊥ ≤ RingHom.ker z.toRingHom from bot_le
  let e : ↥(domain A) ≃ₜ E.locus ⊥ :=
    A.embedding.isEmbedding.toHomeomorph.symm.trans
      (((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr h.symm)).trans (E.homeo ⊥))
  let _ := e.isInducing.regularSpace
  let _ := e.secondCountableTopology
  exact regular_open Z (domain A)

/-- Quasi-compactness is imposed on the scheme, so the analytic
space itself can be noncompact or non-Hausdorff. -/
theorem covered_scheme [CompactSpace X.left] (Z : Set (space X)) : Covered Z := by
  obtain ⟨m,⟨A⟩⟩ := Schemes.exists_cover X
  let W (i : Fin m) := domain (A.chart i)
  let s := Finset.univ.image W
  refine ⟨s,top_unique (fun x _ => ?_),fun V hv => ?_⟩
  · obtain ⟨i,hi⟩ := A.covers (Schemes.origin x)
    have hW : W i ≤ s.sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem W (Finset.mem_univ i))
    apply hW
    change x ∈ range (A.chart i).map
    rw [(A.chart i).image]
    exact hi
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact affine_open _ _

end SharpPeriods.RelativeBetti.Image
