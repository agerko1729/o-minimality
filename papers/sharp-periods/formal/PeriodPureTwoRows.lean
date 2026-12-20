module

public import PeriodPureTwoRows.Line
public import PeriodPureProj

@[expose] public section

/-! # Curve Betti numbers by perfect integration -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureTwoRows
open Schemes


open PureCech PureAtlas PureForms PureGraded PureDegeneration AlgebraicBundleCech
attribute [local instance] PureAtlas.smooth
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left]

structure Numbers (g : ℕ) : Prop where
  rank : ∀k,Module.finrank ℂ (Dual (b:=b) p k idPoint) = bettiNumber g k
  forms : Module.finrank ℂ (PureFibers.canonical p b 1 1) = g
  top : PureFibers.canonical p b 2 1 = ⊤
  bottom : PureFibers.canonical p b 2 2 = ⊥

theorem numbers {g m : ℕ} {C : Cover X m} (T : Regions C b)
    (E : AffineRings.Layout (T.covering p).cochains)
    (h : Counts (diagram T p) g) : Numbers p b g := by
  have val (k j) : PureFibers.canonical p b k j =
      (F (diagram T p) k j).map (integration T p E k).toLinearMap := by
    rw [PureFibers.computes p b T E];rfl
  refine ⟨fun k => (integration T p E k).finrank_eq.symm.trans (h.rank k),?_,?_,?_⟩
  · rw [val,LinearEquiv.finrank_map_eq,h.forms]
  · rw [val,h.top,Submodule.map_top,LinearMap.range_eq_top.mpr (integration T p E 2).surjective]
  rw [val,h.bottom,Submodule.map_bot]

theorem line [IsEmpty Y.left] (A : LineAtlas X) : Numbers p b 0 := by
  have := locallyFinite p
  have := separated p
  let T := A.cover.regions b
  exact numbers p b T (PureFibers.layout p b T) (lineCounts (A.charts p T))

theorem projective : Numbers PureProj.Line.morphism (mark PureProj.Line.scheme) 0 :=
  line _ _ PureProj.Line.presentation

attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule

structure Claims : Prop where
  charts : ∀ {K : Type} [CommRing K] [Algebra ℂ K] (A : AlgebraicPairs.Covering 2 K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V] {f : U →ₗ[ℂ] V}
    (M : Model A n f),
    (∀ x,M.sections ((image (PureSpan.S A) n n).mkQ x) = M.left x) ∧
    (∀ x,M.obstruction ((image (PureSpan.S A) (n+1) n).mkQ x) = M.right x)
  curve : ∀ {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] {g m : ℕ} {C : Cover X m} (T : Regions C b),
    (filtration (diagram T p)).Strict → Table (diagram T p) g → Numbers p b g
  line : Numbers PureProj.Line.morphism (mark PureProj.Line.scheme) 0

theorem verified : Claims where
  charts _ _ _ _ _ _ _ _ _ _ _ M := ⟨M.sections_eq,M.obstruction_eq⟩
  curve p b _ _ _ _ _ _ _ _ T h t := numbers p b T (PureFibers.layout p b T) (t.counts h)
  line := projective

end SharpPeriods.PureTwoRows
