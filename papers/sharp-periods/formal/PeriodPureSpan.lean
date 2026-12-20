module

public import PeriodPureSpan.Charts
public import PeriodPureCurve
public import PeriodPureFibers

@[expose] public section

/-! # Purity on a smooth scheme fiber with projective-line coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSpan
open Cech AlgebraicPairs AlgebraicBundleCech AlgebraicBundleDiagram DeRham


open PureDegeneration PureForms
abbrev Compatible {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering 2 K)
    [∀i,Algebra ℂ (A.ring i)] := ∀i,IsScalarTower ℂ K (A.ring i)

variable (A : Covering 2 ℂ) [∀i,Algebra ℂ (A.ring i)] [Compatible A]
abbrev Line := Charts A PureCurve.incl PureCurve.reverse

theorem line_rows (B : Line A) : ∀ k n : ℕ,2*n ≠ k → RowExact (S A) k n :=
  rows A B.absolute (B.curve PureCurve.verified.line.2.2)
    (B.surj _ PureCurve.line_zero) (B.inj _ PureCurve.line_one)

theorem line (B : Line A) : Tate (S A) :=
  (PureDegeneration.verified.forms _).tate (line_rows A B)

open CategoryTheory AlgebraicGeometry
attribute [local instance] PureFibers.smooth PureFibers.compact

structure Claims : Prop where
  criterion : ∀ {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering 2 K)
    [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)],
    Absolute A → Curve A → Surj A 0 → Inj A 1 → Tate (S A)
  line : ∀(A : Covering 2 ℂ) [∀i,Algebra ℂ (A.ring i)] [Compatible A],
    Line A → Tate (S A)
  fiber : ∀ {B : Schemes.Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Schemes.Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left]
    {C : Schemes.Cover (Schemes.pull P.p x) 2} (T : Schemes.Regions C (Schemes.pullMap P.p x P.i)),
    Line (T.covering (Schemes.pr₂ P.p x)) → PureFibers.Conclusion P x

theorem verified : Claims where
  criterion A _ _ a b c d := (PureDegeneration.verified.forms _).tate (rows A a b c d)
  line A _ _ h := line A h
  fiber P x _ _ _ _ T h := PureFibers.of_rows P x T (line_rows _ h)

end SharpPeriods.PureSpan
