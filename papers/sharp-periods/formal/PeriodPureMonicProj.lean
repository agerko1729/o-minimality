module

public import PeriodPureMonicProj.Atlas

@[expose] public section

/-! # Polarized integral Hodge structures of smooth projective monic curves and their fibers -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)

attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth

abbrev mark:=PureAtlas.mark (scheme H)

theorem smooth (a:H.Regular) : Smooth (morphism H).left:=by
  have h:=H.smooth (atlas H) a
  exact SmoothOfRelativeDimension.smooth 1 (scheme H).hom

variable {U V:Space} (p:U⟶Schemes.affine ℂ) (b:V⟶U)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [CompactSpace U.left] [IsEmpty V.left]

theorem isomorphic (e:scheme H≅U) :
    PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b (PureLaurent.genus m d):=by
  have:=PureCompact.subspace e.inv
  exact H.curve ((atlas H).ofIso e) p b

theorem curves [Smooth (morphism H).left] :
    PurePolar.Realized (morphism H) (DeligneCech.empty (mark H)) ∧
    PureHyperHodge.Curve (morphism H) (mark H) (PureLaurent.genus m d):=
  isomorphic H _ _ (Iso.refl _)

variable {B:Space} [Smooth B.hom] (P:GeometricPeriods.Pair B) (z:Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left]

theorem fiber (v:scheme H ≅ pull P.p z) : PureFibers.Conclusion P z := by
  have h:=(isomorphic H (pr₂ P.p z) (pullMap P.p z P.i) v).2
  exact PureTransfer.pure P z h.strict (h.purity _).1

structure Claims : Prop where
  models : ∀{m d}(H:Data m d), Proj.Standard ℂ (PureMonicProj.p H) (grading H) ∧
    IsProper (morphism H).left ∧ Nonempty (PureDuo.Two (scheme H) H.u H.v) ∧
    (H.Regular ↔ Smooth (morphism H).left)
  hodge : ∀{m d}(H:Data m d) [Smooth (morphism H).left],
    PurePolar.Realized (morphism H) (DeligneCech.empty (mark H)) ∧
    PureHyperHodge.Curve (morphism H) (mark H) (PureLaurent.genus m d)
  transfer : ∀{m d}(H:Data m d) {U V:Space} (p:U⟶Schemes.affine ℂ) (b:V⟶U)
    [IsClosedImmersion b.left] [Smooth p.left] [Smooth (b ≫ p).left] [IsSeparated p.left]
    [CompactSpace U.left] [IsEmpty V.left], (scheme H≅U) →
    PurePolar.Realized p (DeligneCech.empty b) ∧ PureHyperHodge.Curve p b (PureLaurent.genus m d)
  fiber : ∀{m d}(H:Data m d) {B:Space} [Smooth B.hom] (P:GeometricPeriods.Pair B) (z:Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left],
    (scheme H≅pull P.p z) → PureFibers.Conclusion P z

theorem verified : Claims where
  models H:=⟨standard H,proper H,⟨atlas H⟩,smooth H,fun a=>by
    have:Smooth (scheme H).hom:=a
    exact H.regular (atlas H)⟩
  hodge:=@curves
  transfer:=@isomorphic
  fiber:=@fiber

end SharpPeriods.PureMonicProj
