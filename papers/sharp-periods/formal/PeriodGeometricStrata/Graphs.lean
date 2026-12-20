module

public import PeriodGeometricStrata.Points
public import PeriodAlgebraicBundle.Loci

@[expose] public section

/-!
# Recovering a parameter graph from the graphs on algebraic strata
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}
open AlgebraicBundle SharpLN.LN SharpLN.Filtration Converse
variable {V : Schemes.Space} {k v : ℕ} (U : Locus.Domain S k) (f : V ⟶ S)

def restrict : Locus.Domain V k := {z | (z.1,Schemes.along f z.2) ∈ U}

variable [LocallyOfFiniteType S.hom] (T : Partition S univ) (a : RealSpace k → RealSpace v)

theorem graphs : Cycles.mapGraph (Locus.domain U) a =
    ⋃ P ∈ T.pieces, Cycles.mapGraph (Locus.domain (restrict U P.enter)) a := by
  ext z
  constructor
  · rintro ⟨⟨⟨x,y⟩,hy,hx⟩,hv⟩
    obtain ⟨⟨P,hP⟩,⟨w,hw⟩,_⟩ := partitions T y
    refine mem_iUnion₂.mpr ⟨P,hP,⟨(x,w),?_,hx⟩,hv⟩
    change (x,Schemes.along P.enter w) ∈ U
    rwa [hw]
  · intro h
    obtain ⟨P,_,⟨⟨x,y⟩,hy,hx⟩,hv⟩ := mem_iUnion₂.mp h
    exact ⟨⟨(x,Schemes.along P.enter y),hy,hx⟩,hv⟩

theorem assemble {L : Assignment}
    (h : ∀ P ∈ T.pieces, Def L (Cycles.mapGraph (Locus.domain (restrict U P.enter)) a)) :
    Def L (Cycles.mapGraph (Locus.domain U) a) := by
  rw [graphs U T]
  generalize T.pieces = W at h ⊢
  induction W using Finset.induction_on with
  | empty => simp
  | @insert P W hp ih =>
    rw [Finset.set_biUnion_insert]
    exact (h P (Finset.mem_insert_self ..)).union (ih fun Q hQ => h Q (Finset.mem_insert_of_mem hQ))

end SharpPeriods.GeometricStrata
