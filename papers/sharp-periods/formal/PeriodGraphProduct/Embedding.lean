module

public import PeriodRelativeBettiLocal.Invariant

@[expose] public section

/-!
# The union of finitely many disjoint graphs as a topological subspace
-/

noncomputable section

namespace SharpPeriods.GraphProduct

open Set Function Filter CategoryTheory Topology
open RelativeBetti
open Strata (Pull)
open Geometric (locus pos)
open Descent (level insertion)
open scoped Classical Topology
set_option autoImplicit false
variable {S X B Y : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {n : ℕ}


variable (m : Fin n → C(B,Y)) [T2Space Y]
abbrev graphs (p : B × Fin n) := (p.1,m p.2 p.1)

theorem graph_embedding (h : ∀ x,Injective (fun i => m i x)) : IsClosedEmbedding (graphs m) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
  · exact continuous_prod_of_discrete_right.mpr fun i => continuous_id.prodMk (m i).continuous
  · rintro ⟨x,i⟩ ⟨y,j⟩ g
    have e : x=y := congrArg Prod.fst g
    subst y
    exact Prod.ext rfl (h x (congrArg Prod.snd g))
  intro A k
  let U (j : Fin n) := {z : B × Y | (z.1,j)∈A ∧ z.2=m j z.1}
  have t (j : Fin n) : IsClosed (U j) :=
    (k.preimage (continuous_fst.prodMk continuous_const)).inter (isClosed_eq continuous_snd ((m j).continuous.comp continuous_fst))
  have e : graphs m '' A=⋃ j,U j := by
    ext z
    constructor
    · rintro ⟨⟨x,j⟩,p,rfl⟩;exact mem_iUnion.mpr ⟨j,p,rfl⟩
    intro q
    obtain ⟨j,v,w⟩ := mem_iUnion.mp q
    exact ⟨(z.1,j),v,Prod.ext rfl w.symm⟩
  rw [e];exact isClosed_iUnion_of_finite t

omit [T2Space Y] in
theorem acyclic [ContractibleSpace B] {u : X → B} (b : B) (q : B × Y → X)
    (k : IsEmbedding q) (s : ∀ z,u (q z)=z.1) : Descent.Acyclic (range q) (level u b) := by
  simpa only [univ_inter] using Descent.chart (D:=univ) b q k s (fun _ _ _ => Iff.rfl)


end SharpPeriods.GraphProduct
