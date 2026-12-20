module

public import PeriodDiagramKatz.Finite
public import PeriodDiagramKatz.Diagram

@[expose] public section

/-!
# Representing the diagram nodes by relative algebraic cocycles
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

open Cartan AlgebraicBundleForms

variable {L R : Type} [Field L] [CommRing R] [Algebra L R] {n : ℕ}
  {D : Calculus L (Fin n)} (c : Spread.Commuting D) (P : Spread.Smooth L R)

def patch : Node D P.Index R :=
  ⟨P.frame D, P.commutes c,P.frame_const D,P.frame_lift D⟩

def projectionMap : Alt.Space P.Index R →ₗ[L] (patch c P).groups.Cohomology :=
  (patch c P).groups.quotient.comp ((forms _ _).subtype.restrictScalars L)

theorem kills (w : Alt.Space P.Index R) : projectionMap c P (Alt.delta P.vertical w) = 0 := by
  let G := (patch c P).groups
  have hw : (Alt.delta P.vertical w).val ∈ G.exact := ⟨w.val,w.property,rfl⟩
  exact (G.class_zero (G.le hw)).mpr hw

theorem represents (y : (patch c P).groups.Cohomology) :
    ∃ w, Alt.delta P.vertical w = 0 ∧ projectionMap c P w = y := by
  obtain ⟨w,hw,ew⟩ := (patch c P).groups.rep_exists y
  exact ⟨⟨w,hw.1⟩,Subtype.ext hw.2,ew⟩

theorem finite [CharZero L] (h : P.logarithmic = ∅) :
    Module.Finite L (patch c P).groups.Cohomology := by
  have := AlgebraicBundleForms.finiteType P.toLocal
  exact finite_projection (Coframe.relative P h) (projectionMap c P) (kills c P) (represents c P)

variable {K : Type} [Field K] [Algebra K L] [Algebra K R] [IsScalarTower K L R]
  (Q : Coframe.Coordinates K L (Fin n)) (h : P.logarithmic = ∅)

/-- On one node, the derivative on closed relative forms simply
differentiates their coefficients in the absolute coordinates. -/
theorem horizontal (w : Alt.Space P.Index R) (hw : Alt.delta P.vertical w = 0) (i : Fin n) :
    (patch Q.commuting P).connection.op i (projectionMap Q.commuting P w) =
      projectionMap Q.commuting P (along (Affine.field (Q.absolute P h) (.inl i)) w) :=
  (patch Q.commuting P).rule ⟨w.property,congrArg Subtype.val hw⟩ i

end SharpPeriods.DiagramKatz
