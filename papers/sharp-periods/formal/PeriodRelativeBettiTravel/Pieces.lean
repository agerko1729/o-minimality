module

public import PeriodRelativeBettiTravel.Entry
public import PeriodRelativeBettiAtlas.Characters

@[expose] public section

/-!
# A finite simultaneous smooth stratification and generic principal opens
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Set Schemes RelativeBetti AlgebraicGeometry
open scoped Schemes AffineRings

variable {N : ℕ} {X Y S : Space} {i : Y ⟶ X} (C : Hypercover.Pair i N N)
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

section

variable (p : X ⟶ S) [LocallyOfFiniteType S.hom]

theorem selectable : Geometric.Selectable (Supports C p) := by
  have h : ∀ j, Geometric.Selectable (Geometric.Supports (Base.parameter C p j) (𝟙 _)) := by
    intro j
    exact Geometric.selectable (Base.parameter C p j) (𝟙 _)
  exact ((Geometric.selectable p i).both
    (Geometric.Selectable.many Finset.univ (fun j _ => h j))).mono fun _ t =>
      ⟨t.1,fun j => t.2 j (Finset.mem_univ _)⟩

theorem stratify [CompactSpace S.left] :
    ∃ P : Geometric.Partition S univ, ∀ t ∈ P.pieces, Supports C p t.support :=
  Geometric.partition ⊤ (selectable C p)

end

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (p : X ⟶ affine K)
attribute [local instance] Layout.baseFinite

abbrev principal (b : K) : Set (affine K).left := (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum K))

theorem generic_piece (W : Set (affine K).left) (hW : W.Nonempty) :
    ∃ b : K, (principal b ∩ W).Nonempty ∧ ∀ V, V ⊆ principal b ∩ W → Supports C p V := by
  obtain ⟨U,hU,⟨z,hz,hz'⟩,he⟩ := selectable C p W hW
  obtain ⟨_,⟨b,rfl⟩,hz'',hd⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := K)).exists_subset_of_mem_open hz hU
  exact ⟨b,⟨z,hz'',hz'⟩,fun V hV => he V (hV.trans (inter_subset_inter_left _ hd))⟩

theorem generic [IsDomain K] : ∃ b : K, b ≠ 0 ∧ Supports C p (principal b) := by
  obtain ⟨b,⟨z,hz,_⟩,h⟩ := generic_piece C p univ ⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum K),mem_univ _⟩
  refine ⟨b,?_,h _ (fun _ hv => ⟨hv,mem_univ _⟩)⟩
  intro hb
  subst b
  exact ((PrimeSpectrum.mem_basicOpen (0 : K) z).mp hz) (Ideal.zero_mem _)

omit [Algebra.FiniteType ℂ K] in
theorem principal_iff (x : Character K) (b : K) : origin (specMap x) ∈ principal b ↔ x b ≠ 0 :=
  not_congr (Strata.origin_test x b)

end SharpPeriods.Hyperdescent.Pair
