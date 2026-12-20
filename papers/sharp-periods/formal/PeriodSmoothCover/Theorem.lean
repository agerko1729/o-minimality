module

public import PeriodSmoothCover.Source

@[expose] public section

/-!
# Compact lifting by smooth affine schemes
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes


/-- The target need not be affine, separated, reduced or smooth. -/
theorem scheme (X : Schemes.Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] :
    Nonempty (Source X) := by
  obtain ⟨m,⟨C⟩⟩ := Schemes.exists_cover X
  let U := C.chart
  let Z := fun i => Classical.choice (spec (U i).ring)
  refine union (fun i => (Z i).Y) (fun i => (Z i).map ≫ (U i).enter) fun x b hx => ?_
  obtain ⟨i,hi⟩ := C.covers (Schemes.origin b)
  let g := Schemes.along (U i).enter
  have hh : b ∈ range (U i).map := by rw [(U i).image]; exact hi
  obtain ⟨c,hc⟩ := hh
  let d := Schemes.specMap c
  have he : g d = b := hc
  have hg := Schemes.along_embedding (U i).enter
  obtain ⟨φ,hφ,h⟩ := extraction_of_eventually_atTop
    (hx.eventually (hg.isOpen_range.mem_nhds ⟨d,he⟩))
  choose z hz using h
  have ht : Tendsto z atTop (𝓝 d) := hg.isEmbedding.isInducing.tendsto_nhds_iff.mpr (by
    rw [show Schemes.along (U i).enter d = b from he]
    exact (hx.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun j => (hz j).symm))
  obtain ⟨ψ,y,a,hψ,hy,ha,ee⟩ := (Z i).lifts z d ht
  refine ⟨i,φ ∘ ψ,y,a,hφ.comp hψ,hy,?_,fun j => ?_⟩
  · rw [Schemes.along_comp,comp_apply,ha]; exact he
  · rw [Schemes.along_comp,comp_apply,ee]; exact hz _

def Claims : Prop :=
  (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
    ∃ T : Finset (Chart A), Covers T) ∧
  (∀ (X : Schemes.Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left],
    Nonempty (Source X))

theorem verified : Claims := ⟨affine,scheme⟩

end SharpPeriods.SmoothCover
