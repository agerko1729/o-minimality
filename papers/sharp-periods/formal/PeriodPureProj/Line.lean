module

public import PeriodPureProj.Overlap
public import PeriodPureProj.Proper
public import PeriodClosedProjective.ProjectiveSpace

@[expose] public section

/-! # The actual projective line and its canonical Hodge structure -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProj.Line
open Schemes

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev grading := homogeneousSubmodule (Fin 2) ℂ
abbrev scheme : Schemes.Space := space grading
abbrev morphism := PureAtlas.structureMap scheme

theorem standard : Proj.Standard ℂ axes grading :=
  Proj.standard ℂ axes grading (fun i => isHomogeneous_X ℂ i)
    (by rw [axes,aeval_X_left];exact Function.surjective_id)

theorem covered : Covered grading axes west east := by
  have eq := SmoothProj.original_cover axes grading (fun i => isHomogeneous_X ℂ i)
    (by rw [axes,aeval_X_left];exact Function.surjective_id)
  intro x
  have hx : x ∈ ⨆ i, AlgebraicGeometry.Proj.basicOpen grading (axes i) := by rw [eq];trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  fin_cases i
  · exact Or.inl hi
  exact Or.inr hi

def presentation : PureAtlas.LineAtlas scheme := atlas grading axes standard (by decide : west ≠ east) covered charts

instance smooth : Smooth morphism.left := SmoothProj.Closed.projective_space
instance isProper : IsProper morphism.left := proper grading axes standard
instance quasiCompact : CompactSpace scheme.left := compact grading axes standard

attribute [local instance] PureAtlas.smooth

theorem hodge : PureAtlas.TateType morphism (PureAtlas.mark scheme) :=
  PureAtlas.polarized _ _ presentation

theorem iso {X : Space} (e : scheme ≅ X) : Nonempty (PureAtlas.LineAtlas X) :=
  ⟨presentation.ofIso e⟩

attribute [local instance] PureFibers.smooth PureFibers.compact

theorem geometric {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]
    (e : scheme ≅ pull P.p x) : PureFibers.Conclusion P x :=
  PureAtlas.geometric P x (presentation.ofIso e)

end SharpPeriods.PureProj.Line
