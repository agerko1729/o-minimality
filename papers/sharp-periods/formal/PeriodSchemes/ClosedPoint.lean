module

public import PeriodSchemes.Image
public import PeriodSchemes.Chart
public import PeriodSchemes.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

@[expose] public section

/-!
# Every complex point is a closed immersion in a scheme locally of finite type
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {X : Space} (x : Point X)

theorem singleton : range x.left = {origin x} := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    have hu : u = IsLocalRing.closedPoint ℂ := @Subsingleton.elim Ground _ _ _
    rw [hu]
    rfl
  rintro rfl
  exact ⟨_,rfl⟩

instance immersion : IsImmersion x.left := by
  let U := Chart.above (origin x)
  have hu : x ∈ range (along U.enter) := (origin_mem U.enter x).mpr (Chart.above_mem _)
  obtain ⟨a,ha⟩ := hu
  have he : x.left = a.left ≫ U.enter.left := congrArg Over.Hom.left ha.symm
  rw [he]
  infer_instance

instance (priority := 100) closed [LocallyOfFiniteType X.hom] : IsClosedImmersion x.left :=
  ⟨⟨x.left.isEmbedding,singleton x ▸ origin_closed x⟩⟩
end SharpPeriods.Schemes
