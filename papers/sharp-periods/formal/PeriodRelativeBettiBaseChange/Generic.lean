module

public import PeriodRelativeBettiBaseChange.Higher
public import PeriodSchemes.Near

@[expose] public section

/-!
# Universal generic base change for a finite collection of scheme pairs in every degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact Schemes Set Topology
open scoped Schemes Geometric Classical
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space}

theorem smaller {U : Set S.left} (hU : IsOpen U) {x : S.left} (hx : x ∈ U) :
    ∃ C : Chart S, x ∈ C.support ∧ C.support ⊆ U := by
  let D := Chart.above x
  obtain ⟨y,hy⟩ := Chart.above_mem x
  have hg : y ∈ D.enter.left ⁻¹' U := by change D.enter.left y ∈ U; rw [hy]; exact hx
  obtain ⟨_,⟨b,rfl⟩,hb,hs⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := D.ring)).exists_subset_of_mem_open hg
    (hU.preimage D.enter.left.continuous)
  refine ⟨D.smaller b,?_⟩
  change x ∈ range (principal b ≫ D.enter).left ∧ range (principal b ≫ D.enter).left ⊆ U
  rw [Geometric.range_comp_left,principal_range]
  exact ⟨⟨y,hb,hy⟩,image_subset_iff.mpr hs⟩

variable [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Position S) (u : T ⟶ S)

theorem supported {U : Set S.left} (hU : IsOpen U) (h : Geometric.Supports A.p A.i U)
    {x : Point S} (hx : Schemes.origin x ∈ U) : Good A x := by
  obtain ⟨C,he,hs⟩ := smaller hU hx
  let _ : LocallyOfFiniteType (affine C.ring).hom := by rw [← C.enter.w];infer_instance
  let B := target A C.enter
  have hb : Local.Stable B.space := (Local.invariant _ _ (Geometric.Supports.restricted _ _ C.enter h hs)).stable
  obtain ⟨w,hw⟩ := C.image.superset he
  rw [← hw]
  exact (open_good_iff A C.enter (along_embedding C.enter) (specMap w)).mpr (stable B hb _)

theorem local_iso {U : Set S.left} (hU : IsOpen U) (h : Geometric.Supports A.p A.i U)
    {x : Point T} (hx : Schemes.origin (along u x) ∈ U) : Good (target A u) x ∧ IsIso (change A u x) := by
  have k := supported (target A u) (hU.preimage u.left.continuous) (Geometric.Supports.pull A.p A.i u h) hx
  exact ⟨k,change_iso _ _ _ (supported _ hU h hx) k⟩

variable {I : Type} [Finite I] (P : I → Node S)

def Simultaneous (U : Set S.left) := ∀ i, Geometric.Supports (P i).p (P i).i U

def generic := ⋃₀ {U : Set S.left | IsOpen U ∧ Simultaneous P U}

omit [Finite I] [LocallyOfFiniteType S.hom] in
theorem generic_open : IsOpen (generic P) := isOpen_sUnion fun _ h => h.1

theorem generic_dense : Dense (generic P) := by
  let _ := Fintype.ofFinite I
  apply dense_iff_inter_open.mpr
  intro W hw he
  obtain ⟨U,hu,⟨x,hx,hx'⟩,h⟩ :=
    Geometric.Selectable.many Finset.univ (fun i _ => Geometric.selectable (P i).p (P i).i) W he
  exact ⟨x,hx',U ∩ W,⟨hu.inter hw,fun i => h _ Subset.rfl i (Finset.mem_univ i)⟩,hx,hx'⟩

omit [Finite I] in
theorem generic_good (i : I) (n : ℕ) (x : Point S) (hx : Schemes.origin x ∈ generic P) :
    Good (⟨P i,n⟩ : Position S) x := by
  obtain ⟨U,⟨ho,h⟩,hu⟩ := hx
  exact supported _ ho (h i) hu

omit [Finite I] in
theorem generic_iso (i : I) (n : ℕ) (x : Point T) (hx : Schemes.origin (along u x) ∈ generic P) :
    Good (target ⟨P i,n⟩ u) x ∧ IsIso (change ⟨P i,n⟩ u x) := by
  obtain ⟨U,⟨ho,h⟩,hu⟩ := hx
  exact local_iso _ _ ho (h i) hu

end SharpPeriods.RelativeBetti.BaseChange
