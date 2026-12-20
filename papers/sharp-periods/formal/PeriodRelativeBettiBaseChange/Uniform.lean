module

public import PeriodRelativeBettiBaseChange.Dense
public import PeriodRelativeBettiBaseChange.Consecutive

@[expose] public section

/-!
# The entire original sequence on a dense open for arbitrary scheme pairs
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LongExact Schemes Set
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

variable {S T : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  (A : Node S) (u : T ⟶ S)

theorem supported_computes {U : Set S.left} (ho : IsOpen U) (ha : Geometric.Supports A.p A.i U)
    (hu : range u.left ⊆ U) : Computes A u :=
  fun k x => (local_iso (pos A k) u ho ha (hu ⟨Schemes.origin x,rfl⟩)).2

namespace OriginalLES

variable {I : Type} [Finite I] (F : I → Triple S)

def Uniform := ∃ (n : ℕ) (U : Set S.left),IsOpen U ∧ Dense U ∧
  (∀ i t x, Schemes.origin x ∈ U → ∀ k,Good (pos ((F i).node t) k) x) ∧
  (∀ (B : Space) [LocallyOfFiniteType B.hom] [CompactSpace B.left] (v : B ⟶ S), range v.left ⊆ U →
    ∀ m i t,Identifies ((F i).node t) v n m ∧ IsIso (derived ((F i).node t) v) ∧
      IsIso (derivedC ((F i).node t) v)) ∧
  (∀ (B : Space) [Smooth B.hom] [CompactSpace B.left] (v : B ⟶ S), range v.left ⊆ U → ∀ m i, Realizes v (F i) n m)

theorem uniform [CompactSpace S.left] : Uniform F := by
  let P := fun i : I × Tag => (F i.1).node i.2
  obtain ⟨n,_,hn,_⟩ := LongExact.simultaneous F
  obtain ⟨U,hU,hD,h⟩ := dense_support P
  refine ⟨n,U,hU,hD,fun i t _ hx k => supported (pos (P (i,t)) k) hU (h (i,t)) hx,
    fun _ _ _ v hv m i t => ?_,fun _ _ _ v hv m i => ?_⟩
  · have e := supported_computes (P (i,t)) v hU (h (i,t)) hv
    exact ⟨identifies ((F i).node t) v e (Perverse.change _ _ (hn i t) _ (h (i,t)) hv _),both ((F i).node t) v e⟩
  have hc : ComputesAll v (F i) := fun t => supported_computes ((F i).node t) v hU (h (i,t)) hv
  refine gives v (F i) hc (Triple.gives ((F i).change v) n m (fun t => ?_))
  rw [Triple.change_node]
  exact Perverse.change _ _ (hn i t) _ (h (i,t)) hv m

end OriginalLES

end SharpPeriods.RelativeBetti.BaseChange
