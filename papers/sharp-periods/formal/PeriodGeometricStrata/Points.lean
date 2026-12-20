module

public import PeriodGeometricStrata.Partition

@[expose] public section

/-!
# Lifting closed complex points to algebraic strata
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}

open Schemes
variable {X : Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
    (f : X ⟶ S) [IsImmersion f.left] (x : Point S)

theorem lifts : x ∈ range (along f) ↔ origin x ∈ range f.left := by
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨origin y,rfl⟩
  rintro ⟨y,hy⟩
  have he : f.left ⁻¹' {origin x} = {y} := by
    ext z
    exact ⟨fun h => f.left.isEmbedding.injective (h.trans hy.symm),fun h => h ▸ hy⟩
  have hc : IsClosed ({y} : Set X.left) := he ▸ (origin_closed x).preimage f.left.continuous
  obtain ⟨b,hb⟩ := (closedPoints X).surjective ⟨y,hc⟩
  have eq : origin b = y := congrArg Subtype.val hb
  exact ⟨b,origin_injective ((congrArg f.left eq).trans hy)⟩

theorem partitions (D : Partition S univ) (x : Point S) :
    ∃! T : {T // T ∈ D.pieces}, ∃ y, along T.val.enter y = x := by
  obtain ⟨T,hT,hx⟩ := D.covers (origin x) (mem_univ _)
  refine ⟨⟨T,hT⟩,(lifts T.enter x).mpr hx,fun Q hQ => Subtype.ext ?_⟩
  by_contra hn
  exact Set.disjoint_left.mp (D.disjoint Q.val Q.property T hT hn)
    ((lifts Q.val.enter x).mp hQ) hx

end SharpPeriods.GeometricStrata
