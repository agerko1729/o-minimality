module

public import PeriodPureHyperelliptic.Holomorphic
public import PeriodPureHyperelliptic.Polynomial
public import PeriodPureTwoRows

@[expose] public section

/-! # Curve Hodge numbers and intrinsic holomorphic coordinates by integration -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open Schemes


open PureTwoRows PureCech PureAtlas PureForms PureGraded PureDegeneration AlgebraicBundleCech
attribute [local instance] PureAtlas.smooth
variable {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
  [IsSeparated p.left] [CompactSpace X.left]

variable {l : ℕ} {C : Cover X l} (T : Regions C b) (E : AffineRings.Layout (T.covering p).cochains)

/-- The perfect integral pairing restricted to one filtration step. -/
def step (k : ℕ) (j : ℤ) : F (diagram T p) k j ≃ₗ[ℂ] PureFibers.canonical p b k j :=
  (integration T p E k).ofSubmodules _ _ (by rw [PureFibers.computes p b T E];rfl)

theorem step_eq (k j t) : (step p b T E k j t).val = integration T p E k t.val := rfl

variable {g : ℕ} (H : Data g) (Z : Two X H.u H.v) [IsEmpty Y.left]
  (V : Regions Z.cover b) (J : AffineRings.Layout (V.covering p).cochains)

def charted : F (diagram V p) 1 1 ≃ₗ[ℂ] PureCurve.Sections (Data.canonical g) :=
  H.holomorphic (Z.charts p V)

def holomorphic : PureFibers.canonical p b 1 1 ≃ₗ[ℂ] PureCurve.Sections (Data.canonical g) :=
  (step p b V J 1 1).symm.trans (charted p b H Z V)

theorem recover {U V W : Type} [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W] (e : U ≃ₗ[ℂ] V) (a : U ≃ₗ[ℂ] W) (x) :
    e.symm.trans a (e x) = a x := congrArg a (e.symm_apply_apply x)

theorem recoverStep (x : F (diagram V p) 1 1) :
    holomorphic p b H Z V J (step p b V J 1 1 x) = charted p b H Z V x :=
  recover (step p b V J 1 1) (charted p b H Z V) x

theorem reads (x : cycles (filtration (diagram V p)) 1 1) :
    holomorphic p b H Z V J (step p b V J 1 1 (PureGraded.cls (filtration (diagram V p)) 1 1 x)) =
      PureCurve.readLow (Data.canonical g) (H.B.coeff (H.westForm (Z.charts p V) 1
        (x.val.val PureSpan.west 1))).re := by
  rw [recoverStep]
  exact H.holomorphic_eq (Z.charts p V) x

include Z in
theorem curve : PureFibers.strict p b ∧ Numbers p b g := by
  have := locallyFinite p
  have := separated p
  let V := Z.cover.regions b
  let W := Z.charts p V
  exact ⟨(PureFibers.strict_on p b V).mpr (H.strict W),numbers p b V (PureFibers.layout p b V)
    ((H.table W).counts (H.strict W))⟩

structure Claims : Prop where
  examples : ∀g, (exampleCurve g).f = Polynomial.X ^ (2*(g+1)) + 1 ∧
    Algebra.Smooth ℂ (exampleCurve g).R
  tables : ∀{g : ℕ}(H : Data g) {A : AlgebraicPairs.Covering 2 ℂ} [∀i,Algebra ℂ (A.ring i)]
    [PureSpan.Compatible A],PureSpan.Charts A H.u H.v →
    Table (PureSpan.S A) g ∧ (filtration (PureSpan.S A)).Strict
  geometric : ∀{g : ℕ}(H : Data g) {X Y : Space} (p : X ⟶ affine ℂ) (b : Y ⟶ X)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left] [IsEmpty Y.left] (Z : Two X H.u H.v),
      PureFibers.strict p b ∧ Numbers p b g ∧ ∀ (V : Regions Z.cover b)
      (J : AffineRings.Layout (V.covering p).cochains) (x : cycles (filtration (diagram V p)) 1 1),
      holomorphic p b H Z V J (step p b V J 1 1 (PureGraded.cls _ 1 1 x)) =
        PureCurve.readLow (Data.canonical g) (H.B.coeff (H.westForm (Z.charts p V) 1
          (x.val.val PureSpan.west 1))).re

theorem verified : Claims where
  examples _ := ⟨rfl,inferInstance⟩
  tables H _ _ _ W := ⟨H.table W,H.strict W⟩
  geometric H _ _ p b _ _ _ _ _ _ Z := ⟨(curve p b H Z).1,(curve p b H Z).2,reads p b H Z⟩

end SharpPeriods.PureHyperelliptic
