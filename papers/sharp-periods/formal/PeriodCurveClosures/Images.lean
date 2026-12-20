module

public import PeriodCurveClosures.Closed

@[expose] public section

/-!
# Closures of images of integral curve schemes in any separated scheme
-/

noncomputable section

namespace SharpPeriods.CurveClosures

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {X Y:Space} (Z:Closeds X.left)
theorem integral (h:IsIrreducible (Z:Set X.left)) : AlgebraicGeometry.IsIntegral (source Z).left := by
  let f := (inclusion Z).left
  have u : IrreducibleSpace (range f) := isIrreducible_iff_irreducibleSpace.mp ((support Z).symm ▸ h)
  let e := f.isClosedEmbedding.isEmbedding.toHomeomorph.symm
  have i := (IrreducibleSpace.isIrreducible_univ (range f)).image e e.continuous.continuousOn
  rw [image_univ,range_eq_univ.mpr e.surjective] at i
  have : PreirreducibleSpace (source Z).left := ⟨i.2⟩
  have : IrreducibleSpace (source Z).left := ⟨⟨i.1.choose⟩⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
theorem bounded [AlgebraicGeometry.IsIntegral (source Z).left] (u:degree (source Z)≤1) : Narrow (X:=X) Z := by
  intro A _ b B c h
  let f := (inclusion Z).left
  have w : f ⁻¹' B≠univ := by
    intro e
    apply h
    exact b.trans ((support Z).symm.subset.trans (range_subset_iff.mpr fun x =>
      show x∈f ⁻¹' B from e.symm ▸ mem_univ x))
  have r := DeligneDimensionBound.proper (X:=source Z) (Cardinal.le_one_iff.mp u).symm (c.preimage f.continuous) w
  refine (r.image f).subset ?_
  rintro x ⟨a,t⟩
  obtain ⟨y,rfl⟩ := (support Z).symm.subset (b a)
  exact ⟨y,t,rfl⟩

theorem image [AlgebraicGeometry.IsIntegral Y.left] (f:Y⟶X) (t:degree Y≤1) :
    Narrow (X:=X) (closure (range f.left)) := by
  let S : Closeds X.left := ⟨closure (range f.left),isClosed_closure⟩
  have a := (IrreducibleSpace.isIrreducible_univ Y.left).image _ f.left.continuous.continuousOn
  rw [image_univ] at a
  have := integral S a.closure
  obtain ⟨g,e⟩ := DeligneIrreducibleComponents.lifts S f subset_closure
  have s : DenseRange g.left := by
    intro y
    let b := (inclusion S).left
    have u : b '' range g.left=range f.left := by rw [←e,←range_comp];rfl
    rw [b.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,u]
    exact (support S).subset (mem_range_self y)
  exact bounded S ((domination g s).trans t)


end SharpPeriods.CurveClosures
