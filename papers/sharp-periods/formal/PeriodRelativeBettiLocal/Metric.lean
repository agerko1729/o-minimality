module

public import PeriodRelativeBetti.Finite
public import PeriodRelativeBettiStrata.Products

@[expose] public section

/-!
# Contractible metrizable neighborhoods in the complex topology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry TopologicalSpace unitInterval
open scoped Schemes AffineRings Topology

variable {X : Type} [TopologicalSpace X] {U : Set X} {x : X}

theorem contracted (hx : x ∈ U) (H : Contraction x U) : ContractibleSpace U := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  let c : U := ⟨x,hx⟩
  have h : (ContinuousMap.const U c).Homotopic (ContinuousMap.id U) :=
    ⟨⟨⟨fun z => ⟨H.path z,H.within z.1 z.2⟩,H.path.continuous.subtype_mk _⟩,
      fun y => Subtype.ext (H.start y),fun y => Subtype.ext (H.finish y)⟩⟩
  exact ⟨c,h.symm⟩

theorem interval : ContractibleSpace I := (convex_Icc _ _).contractibleSpace ⟨0,by simp⟩

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom]

theorem chart_metric (A : Schemes.Chart S) {V : Set (Schemes.Point S)} (h : V ⊆ range A.map) :
    MetrizableSpace V := by
  let E := AffineRings.affine A.ring
  have e : AffineRings.V (⊥ : Ideal A.ring) = univ := eq_univ_of_forall fun z =>
    show ⊥ ≤ RingHom.ker z.toRingHom from bot_le
  let v : Schemes.Character A.ring ≃ₜ E.locus ⊥ :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr e.symm)).trans (E.homeo ⊥)
  let _ : MetrizableSpace (Schemes.Character A.ring) := v.isEmbedding.metrizableSpace
  exact (A.embedding.isEmbedding.homeomorphOfSubsetRange h).symm.isEmbedding.metrizableSpace

theorem metric_basis (s : Schemes.Point S) (W : Set (Schemes.Point S)) (hW : W ∈ 𝓝 s) :
    ∃ U : Opens (Schemes.Point S), s ∈ U ∧ (U : Set (Schemes.Point S)) ⊆ W ∧
      MetrizableSpace (U : Set (Schemes.Point S)) ∧ ContractibleSpace (U : Set (Schemes.Point S)) := by
  let A := Schemes.Chart.above (Schemes.origin s)
  have hs : s ∈ range A.map := A.image.superset (Schemes.Chart.above_mem _)
  obtain ⟨U,ho,hx,hU,⟨H⟩⟩ := contracts_scheme S s _ (Filter.inter_mem hW (A.embedding.isOpen_range.mem_nhds hs))
  exact ⟨⟨U,ho⟩,hx,hU.trans inter_subset_left,chart_metric A (hU.trans inter_subset_right),contracted hx H⟩

end SharpPeriods.RelativeBetti.Local
