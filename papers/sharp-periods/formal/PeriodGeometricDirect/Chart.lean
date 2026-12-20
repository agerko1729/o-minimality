module

public import PeriodGeometricDirect.Basis

@[expose] public section

/-!
# One principal open works for a finite range of degrees of any algebraic pair
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open AlgebraicBundleDiagram AlgebraicBundleSheet GeometricDiagram
open scoped AffineRings Schemes
open Hyperdescent.Pair
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite

variable {K : Type} [CommRing K] [Algebra ℂ K]
  {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom]
  (p : X ⟶ S) (i : Y ⟶ X) (k : ℕ) (j : Schemes.affine K ⟶ S)

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  [Algebra.FiniteType ℂ K] [IsDomain K]

omit [LocallyOfFiniteType S.hom] [CompactSpace X.left] [IsDomain K] in
theorem finite : LocallyOfFiniteType (Schemes.pull p j).hom := by
  have : LocallyOfFiniteType (p.left ≫ S.hom) := by rw [p.w]; infer_instance
  have : LocallyOfFiniteType p.left := locallyOfFiniteType_of_comp _ S.hom
  change LocallyOfFiniteType (Limits.pullback.snd p.left j.left ≫ (Schemes.affine K).hom)
  infer_instance

omit [LocallyOfFiniteType S.hom] [Algebra.FiniteType ℂ K] [IsDomain K] in
theorem compact : CompactSpace (Schemes.pull p j).left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have : QuasiCompact p.left := inferInstance
  exact QuasiCompact.compactSpace_of_compactSpace (Schemes.pr₂ p j).left

theorem chart : ∃ a : K, a ≠ 0 ∧ ∀ b : K,a ∣ b →
    Algebra.IsStandardSmooth ℂ (Schemes.Away b) ∧
      ∀ n ≤ k, Nonempty (Basis p i n (Schemes.principal b ≫ j)) := by
  let q := Schemes.pr₂ p j
  let m := Schemes.pullMap p j i
  have := finite p j
  have := compact p j
  obtain ⟨C⟩ := Hypercover.closed m (k+2)
  let D := Hyperdescent.Pair.standard C q
  obtain ⟨a,ha,h⟩ := transport q m C D
  have : ∀ i,Algebra.Smooth ℂ (D.rings.R i) := D.smooth
  have step (n : Fin (k+1)) : ∃ d : K,d ≠ 0 ∧ ∀ b,d ∣ b →
      Algebra.IsStandardSmooth ℂ (Schemes.Away b) ∧ Nonempty (Basis p i n (Schemes.principal b ≫ j)) := by
    obtain ⟨U,_⟩ := h n (by have := n.isLt; omega)
    exact shrink p i n j D.rings a ha U.down
  choose c hc he using step
  refine ⟨∏ n,c n,Finset.prod_ne_zero_iff.mpr (fun n _ => hc n),fun b hb => ?_⟩
  have H (n : Fin (k+1)) := he n b ((Finset.dvd_prod_of_mem c (Finset.mem_univ n)).trans hb)
  exact ⟨(H 0).1,fun n hn => (H ⟨n,by omega⟩).2⟩

end SharpPeriods.GeometricDirect
