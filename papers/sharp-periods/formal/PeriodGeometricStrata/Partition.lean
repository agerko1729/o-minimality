module

public import PeriodGeometricStrata.Integral

@[expose] public section

/-!
# Full stratification from generic existence on integral subvarieties
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}
variable (P : Piece S → Prop) (H : Set S.left → Prop)

/-- On an integral site passing the support tests, a further nonempty
relative open solves the geometric problem. -/
def Generic : Prop := ∀ A : Site S, H A.support →
  ∃ T : Piece S, P T ∧ ∃ U : Set S.left, IsOpen U ∧ T.support = U ∩ A.support

variable {P H} [LocallyOfFiniteType S.hom] [CompactSpace S.left]

/-- The auxiliary support tests allow all earlier frontiers to be
imposed at each step of Noetherian induction. -/
theorem Generic.partition (h : Generic P H) (hs : Selectable H) (W : TopologicalSpace.Closeds S.left)
    {F : Set S.left → Prop} (hf : Selectable F) :
    ∃ D : Partition S W, ∀ T ∈ D.pieces, P T ∧ H T.support ∧ F T.support := by
  have := noetherian S
  induction W using WellFoundedLT.induction generalizing F with
  | ind W ih =>
    by_cases hw : W = ⊥
    · subst W
      exact ⟨⟨∅,by simp,by simp,by simp,by simp⟩,by simp⟩
    obtain ⟨A,ha,he,hq⟩ := integral W hw (hs.both hf)
    obtain ⟨T,hT,U,ho,hu⟩ := h A (hq A.support Subset.rfl).1
    have ht := hu.subset.trans inter_subset_right
    have hc : IsClosed ((W : Set S.left) \ T.support) := by
      rw [hu,sdiff_inter]
      exact (W.isClosed.sdiff ho).union he
    let V : TopologicalSpace.Closeds S.left := ⟨W \ T.support,hc⟩
    have hv : V < W := by
      refine lt_of_le_of_ne sdiff_subset fun eq => ?_
      obtain ⟨x,hx⟩ := T.nonempty
      have hy : x ∈ V := eq.symm ▸ ha (ht hx)
      exact hy.2 hx
    obtain ⟨D,hD⟩ := ih V hv (hf.both (Selectable.closed (isClosed_closure (s := T.support))))
    refine ⟨Partition.add T D (ht.trans ha) hc (fun _ e => (hD _ e).2.2.2),?_⟩
    change ∀ Q ∈ insert T D.pieces, P Q ∧ H Q.support ∧ F Q.support
    rw [Finset.forall_mem_insert]
    exact ⟨⟨hT,hq _ ht⟩,fun Q e => ⟨(hD Q e).1,(hD Q e).2.1,(hD Q e).2.2.1⟩⟩

theorem Generic.all (h : Generic P H) (hs : Selectable H) :
    ∃ D : Partition S univ, ∀ T ∈ D.pieces, P T ∧ H T.support := by
  obtain ⟨D,hD⟩ := h.partition hs ⊤ hs
  exact ⟨D,fun _ e => ⟨(hD _ e).1,(hD _ e).2.1⟩⟩

end SharpPeriods.GeometricStrata
