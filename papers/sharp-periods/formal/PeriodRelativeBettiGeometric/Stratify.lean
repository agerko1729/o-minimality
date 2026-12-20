module

public import PeriodRelativeBettiGeometric.Partition
public import PeriodRelativeBettiGeometric.Base
public import PeriodRelativeBetti.Finite

@[expose] public section

/-!
# Algebraic stratification for arbitrary finite families of closed scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Classical Schemes

variable {S X Y T : Schemes.Space} (p : X ⟶ S) (f : Y ⟶ X) (u : T ⟶ S)
  [LocallyOfFiniteType X.hom]

scoped instance pull_finite [LocallyOfFiniteType T.hom] :
    LocallyOfFiniteType (Schemes.pull p u).hom := by
  have : LocallyOfFiniteType (p.left ≫ S.hom) := by rw [p.w];infer_instance
  let _ := locallyOfFiniteType_of_comp p.left S.hom
  rw [← (Schemes.pr₂ p u).w]
  infer_instance

variable [CompactSpace X.left]

scoped instance pull_compact [CompactSpace T.left] : CompactSpace (Schemes.pull p u).left := by
  let _ := noetherian X
  exact QuasiCompact.compactSpace_of_compactSpace (Schemes.pr₂ p u).left

variable [LocallyOfFiniteType S.hom] [IsClosedImmersion f.left]

theorem selectable : Selectable (Supports p f) := by
  let _ := IntegralChains.of_closed f
  unfold Supports
  rw [Schemes.closed_image]
  exact select_pattern fun D => pattern p D f.left.isClosedEmbedding.isClosed_range

/-- Each contractible metric parameter space mapping to the complex
points of a stratum admits products on a finite open cover of the
pulled-back total space, compatible with the relative part and all
overlaps. This also applies to every path in the stratum. -/
theorem stratify [CompactSpace S.left] :
    ∃ D : Partition S univ, ∀ T ∈ D.pieces, Supports p f T.support :=
  partition ⊤ (selectable p f)

theorem stratify_many [CompactSpace S.left] {ι : Type*} (s : Finset ι)
    (V Z : ι → Schemes.Space) (g : ∀ i, V i ⟶ S) (a : ∀ i, Z i ⟶ V i)
    [∀ i, LocallyOfFiniteType (V i).hom] [∀ i, CompactSpace (V i).left]
    [∀ i, IsClosedImmersion (a i).left] :
    ∃ D : Partition S univ, ∀ T ∈ D.pieces, ∀ i ∈ s, Supports (g i) (a i) T.support :=
  partition ⊤ (Selectable.many s (fun i _ => selectable (g i) (a i)))

theorem stratify_pull [CompactSpace S.left] :
    ∃ D : Partition S univ, ∀ T ∈ D.pieces, ∀ (V : Schemes.Space) (u : V ⟶ S), range u.left ⊆ T.support →
      Supports (Schemes.pr₂ p u) (Schemes.pullMap p u f) univ := by
  obtain ⟨D,hD⟩ := stratify p f
  exact ⟨D,fun T hT _ u hu => Supports.restricted p f u (hD T hT) hu⟩

end SharpPeriods.RelativeBetti.Geometric
