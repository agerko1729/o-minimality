module

public import PeriodPureTransfer
public import PeriodPureHyperHodge.Examples

@[expose] public section

/-! # Integral Hodge structures in every degree on projective curves of unbounded genus -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperHodge
open PureCurve PureDouble PureHyperelliptic
open CategoryTheory AlgebraicGeometry Schemes PureAtlas PureFibers PureDegeneration
attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth
variable {g : ℕ} (H : Data g)

abbrev SchemeHodge := Curve (PureHyperScheme.morphism H) (PureHyperScheme.mark H) g
abbrev Rotated (M : Rotation H) (m : ℕ) := PureRotation.Result
  (PureAtlas.full (PureHyperScheme.morphism H) (PureHyperScheme.mark H) 1)
  (M.T (PureHyperScheme.atlas H) (PureHyperScheme.morphism H) (PureHyperScheme.mark H))
  m (canonical (PureHyperScheme.morphism H) (PureHyperScheme.mark H) 1)

theorem scheme (M : Rotation H) {m : ℕ} (s : M.Spectrum m) : SchemeHodge H ∧ Rotated H M m :=
  ⟨M.hodge (PureHyperScheme.atlas H) _ _ m s,M.result (PureHyperScheme.atlas H) _ _ m s⟩

theorem even (g : ℕ) : SchemeHodge (exampleCurve g) ∧ Rotated _ (rotation g) (order g) :=
  scheme _ _ (spectrum g)

theorem odd (g : ℕ) (h : 0<g) : SchemeHodge (Odd.model g h) ∧ Rotated _ (Odd.turn g h) (4*g) :=
  scheme _ _ (Odd.spectrum g h)

variable {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
  [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]

theorem fiber (M : Rotation H) {m : ℕ} (t : M.Spectrum m) (A : Two (pull P.p x) H.u H.v) :
    PureFibers.Conclusion P x := by
  have h := M.hodge A (pr₂ P.p x) (pullMap P.p x P.i) m t
  exact PureTransfer.pure P x h.strict (h.purity _).1

theorem isomorphic (M : Rotation H) {m : ℕ} (t : M.Spectrum m)
    (e : PureHyperScheme.scheme H ≅ pull P.p x) : PureFibers.Conclusion P x :=
  fiber H P x M t ((PureHyperScheme.atlas H).ofIso e)

structure Claims : Prop where
  even : ∀g, SchemeHodge (exampleCurve g) ∧ Rotated _ (rotation g) (order g)
  odd : ∀g (h:0<g), SchemeHodge (Odd.model g h) ∧ Rotated _ (Odd.turn g h) (4*g)
  rotation : ∀{g}(H : Data g) (M : Rotation H) {m}, M.Spectrum m → SchemeHodge H ∧ Rotated H M m
  fiber : ∀{g}(H : Data g) {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left]
    (M : Rotation H) {m : ℕ}, M.Spectrum m → (PureHyperScheme.scheme H ≅ pull P.p x) → PureFibers.Conclusion P x

theorem verified : Claims where
  even := even
  odd := odd
  rotation := scheme
  fiber := isomorphic

end SharpPeriods.PureHyperHodge
