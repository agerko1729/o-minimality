module

public import PeriodPureThirdKind.Period

@[expose] public section

/-! # Differentials of the third kind on smooth integral projective curves -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureThirdKind
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PurePrincipal PureResidueLift PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {B:Type}[CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g) {x:Point X}

variable (X)[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth

def Conclusion (X:Schemes.Space):=
  Nonempty (Presentation X) ∧ (∃A:Atlas (SpaceOf X),Algebraic A) ∧
  ∀(A:Atlas (SpaceOf X))(h:Algebraic A)(E:Presentation X)(M:Finset (Point X)),
    Nonempty (PureMarks.System A M) ∧
    (∀v:Values X,(∀x∉M,v x=0)→(Result A h E M v↔∑x∈M,v x=0)) ∧
    ∀(S:PureMarks.System A M)(v:Value M),∑i,v i=0→
      ∃y∈flag A M,S.periods y=v ∧ Represents A h E M y (coefficients M v)

theorem scheme :Conclusion X:=by
  have:=PureIntrinsic.points X
  have:=PureCharts.hausdorff (PureIntrinsic.map X)
  have:T2Space (SpaceOf X):=inferInstanceAs (T2Space (Point X))
  have:CompactSpace (SpaceOf X):=inferInstanceAs (CompactSpace (Point X))
  obtain ⟨_,k,_⟩:=PureIntrinsic.curve X
  exact ⟨projective X,k.1,fun A h E M=>⟨PureMarks.select A M,prescribed A h E M,realize A h E M⟩⟩

structure Claims :Prop where
  curves : ∀(X:Schemes.Space)[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom],Conclusion X
  residues : ∀{X:Schemes.Space}[T2Space (Point X)][CompactSpace (Point X)]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(E:Presentation X)(M:Finset (Point X))
    (v:Values X),(∀x∉M,v x=0)→(Result A h E M v↔∑x∈M,v x=0)

theorem verified :Claims where
  curves:=@scheme
  residues A h E M v p:=prescribed A h E M v p

end SharpPeriods.PureThirdKind
