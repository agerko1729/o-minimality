module

public import PeriodPureHyperHodge.Rotation

@[expose] public section

/-! # The actual Betti action on holomorphic coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperHodge
open PureCurve PureDouble PureHyperelliptic
namespace Rotation
variable {g : ℕ} {H : Data g} (M : Rotation H)
open Schemes PureActions PureAtlas PureCech PureGraded PureForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {X Y : Space} (F : Two X H.u H.v) (p : X ⟶ affine ℂ) (b : Y ⟶ X) [IsEmpty Y.left]

def covered := M.maps.named F F p p b b (𝟙 Y) (unmarked _ _)

theorem left : F.l ≫ (M.covered F p b).proj = specMap M.w ≫ F.l :=
  M.maps.left F F

abbrev T := PureActions.betti (M.covered F p b) 1

theorem integral : MapsTo (M.T F p b) (PureAtlas.integral p b 1) (PureAtlas.integral p b 1) :=
  PureActions.integral (M.covered F p b) 1

variable [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left]
    [IsSeparated p.left] [CompactSpace X.left]

variable (U : Regions F.cover b) (E : AffineRings.Layout (U.covering p).cochains)

theorem key (x : cycles (filtration (AlgebraicBundleCech.diagram U p)) 1 1)
    (i : Fin (Length (Data.canonical g))) :
    holomorphic p b H F U E (classOf U E 1 1 x) i =
      (H.B.coeff (PureActions.form PureSpan.west (F.charts p U).w 1 (x.val.val PureSpan.west 1))).re.coeff i.val :=
  congrFun (PureHyperelliptic.reads p b H F U E x) i

theorem cycle (x : cycles (filtration (AlgebraicBundleCech.diagram U p)) 1 1)
    (i : Fin (Length (Data.canonical g))) :
    holomorphic p b H F U E (classOf U E 1 1 (liftCycle (M.covered F p b) U U x)) i =
    M.character i.val * holomorphic p b H F U E (classOf U E 1 1 x) i := by
  rw [key,key,west_cell F F (M.covered F p b) U U M.w (M.left F p b),M.eigen]

theorem action (x : PureFibers.canonical p b 1 1) :
    ∃y : PureFibers.canonical p b 1 1,
      M.T F p b x.val = y.val ∧ ∀i,holomorphic p b H F U E y i =
        M.character i.val * holomorphic p b H F U E x i := by
  obtain ⟨z,rfl⟩ := PureActions.onto U E 1 1 x
  exact ⟨classOf U E 1 1 (liftCycle (M.covered F p b) U U z),
    PureActions.natural _ U U E E _ _ z,M.cycle F p b U E z⟩

end Rotation
end SharpPeriods.PureHyperHodge
