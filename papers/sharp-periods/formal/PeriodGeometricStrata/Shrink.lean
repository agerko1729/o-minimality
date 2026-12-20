module

public import PeriodGeometricStrata.Partition
public import PeriodSchemes.Away

@[expose] public section

/-!
# Solving a generic problem on principal open sets
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricStrata

open scoped Schemes
open SharpPeriods.RelativeBetti.Geometric

variable {S : Schemes.Space}

namespace Site
variable (A : Site S) (a : A.R) (ha : a ≠ 0)

def shrink : Site S := by
  have : IsDomain (Schemes.Away a) := IsLocalization.Away.isDomain _ ha
  have : Algebra.FiniteType ℂ (Schemes.Away a) :=
    Algebra.FiniteType.trans (S := A.R) inferInstance inferInstance
  exact A.sub (Schemes.principal a)

theorem shrink_open : ∃ U : Set S.left, IsOpen U ∧ (A.shrink a ha).support = U ∩ A.support := by
  have : IsDomain (Schemes.Away a) := IsLocalization.Away.isDomain _ ha
  have : Algebra.FiniteType ℂ (Schemes.Away a) :=
    Algebra.FiniteType.trans (S := A.R) inferInstance inferInstance
  exact A.sub_open (Schemes.principal a)

theorem shrink_inside : (A.shrink a ha).support ⊆ A.support := by
  obtain ⟨U,_,he⟩ := A.shrink_open a ha
  rw [he]
  exact inter_subset_right

end Site

variable {P : Piece S → Prop} {H : Set S.left → Prop}

theorem generic (h : ∀ A : Site S, H A.support →
    ∃ (a : A.R) (ha : a ≠ 0) (hs : Smooth (A.shrink a ha).space.hom),
      P (@Site.piece _ (A.shrink a ha) hs)) : Generic P H := by
  intro A hA
  obtain ⟨a,ha,hs,hP⟩ := h A hA
  exact ⟨_,hP,A.shrink_open a ha⟩

end SharpPeriods.GeometricStrata
