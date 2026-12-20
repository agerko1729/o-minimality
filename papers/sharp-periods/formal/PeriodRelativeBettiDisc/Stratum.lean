module

public import PeriodRelativeBettiDisc.Boundary
public import PeriodRelativeBettiGeometric.Partition

@[expose] public section

/-!
# A meromorphic curve eventually lies in one and only one stratum
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle Monodromy
open scoped Classical Topology Schemes CurveTest.DiscGerm

variable {S T : Schemes.Space} (i : S ⟶ T) [IsImmersion i.left]
  [LocallyOfFiniteType T.hom] (B : Geometric.Partition S univ) (g : ℂ → Schemes.Point T)
  (h : MeromorphicMap g) (v : Visits g i)

instance composed (D : Geometric.Piece S) : IsImmersion (D.enter ≫ i).left :=
  inferInstanceAs (IsImmersion (D.enter.left ≫ i.left))

include h in
theorem persistent (D : Geometric.Piece S) (hd : Visits g (D.enter ≫ i)) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), Schemes.origin (g z) ∈ range (D.enter ≫ i).left := by
  obtain ⟨V,A,he⟩ := nearby g (D.enter ≫ i) h hd
  filter_upwards [he] with z hz
  rw [hz]
  exact ⟨Schemes.origin (Op.point V (A.point z)),rfl⟩

include h v in
theorem partition : ∃! D : Geometric.Piece S, D ∈ B.pieces ∧ Visits g (D.enter ≫ i) := by
  have hh : ∃ᶠ z in 𝓝[≠] (0:ℂ), ∃ D : B.pieces, Schemes.origin (g z) ∈ range (D.val.enter ≫ i).left := by
    refine v.mono fun z ⟨x,hx⟩ => ?_
    obtain ⟨D,hD,y,hy⟩ := B.covers x (mem_univ _)
    exact ⟨⟨D,hD⟩,y,(congrArg i.left hy).trans hx⟩
  obtain ⟨⟨D,hD⟩,hD'⟩ := frequently_exists.mp hh
  refine ⟨D,⟨hD,hD'⟩,fun E ⟨hE,hE'⟩ => ?_⟩
  by_contra he
  obtain ⟨z,⟨a,ha⟩,⟨b,hb⟩⟩ := (hE'.and_eventually (persistent i g h D hD')).exists
  have eq : E.enter.left a = D.enter.left b := i.left.isEmbedding.injective (ha.trans hb.symm)
  exact Set.disjoint_left.mp (B.disjoint E hE D hD he) (show E.enter.left a ∈ E.support from ⟨a,rfl⟩) ⟨b,eq.symm⟩

include h v in
theorem lies : ∃ D ∈ B.pieces, ∀ᶠ c in atBot, ∃! f, GoodLift g (D.enter ≫ i) c f := by
  obtain ⟨D,⟨hD,hd⟩,_⟩ := partition i B g h v
  exact ⟨D,hD,unique g (D.enter ≫ i) h hd⟩

end SharpPeriods.RelativeBetti.DiscMonodromy
