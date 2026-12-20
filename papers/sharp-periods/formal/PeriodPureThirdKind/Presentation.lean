module

public import PeriodPureThirdKind.Criterion

@[expose] public section

/-! # Finite presentations with one-dimensional obstruction -/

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

def Parameters (R:Type) [CommRing R][Algebra ℂ R]:=∀x:Character R, PureFiniteLine.I x≠⊥ →
  ∃s z:R,x s=1 ∧ z∈PureFiniteLine.I x ∧ z≠0 ∧ ∀y∈PureFiniteLine.I x,z ∣ s*y

structure Presentation (X:Schemes.Space) where
  R:Type
  S:Type
  B:Type
  [cr:CommRing R]
  [cs:CommRing S]
  [cb:CommRing B]
  [ar:Algebra ℂ R]
  [as':Algebra ℂ S]
  [ab:Algebra ℂ B]
  [dr:IsDomain R]
  [ds:IsDomain S]
  [db:IsDomain B]
  f:R→ₐ[ℂ]B
  g:S→ₐ[ℂ]B
  D:PureDuo.Two X f g
  a:R
  b:S
  model:Model D a b
  n:ℕ
  data:PureDuo.Data f g n
  first:Parameters R
  second:Parameters S

attribute [instance] Presentation.cr Presentation.cs Presentation.cb Presentation.ar Presentation.as'
  Presentation.ab Presentation.dr Presentation.ds Presentation.db

open PureCurve (L incl reverse)
variable [Algebra P R][Algebra P S][Algebra L B]
    [IsScalarTower ℂ P R][IsScalarTower ℂ P S][IsScalarTower ℂ L B]
    [IsDomain R][IsDomain S][IsDomain B] [Smooth X.hom]

include D in
theorem reciprocal {J:Type}[Fintype J][DecidableEq J] (v:PureSerre.Raw f g J)
    (l:PureExtension.Away incl f)(r:PureExtension.Away reverse g):Nonempty (Presentation X):=by
  have m:Model D (T R) (T S):=by
    refine ⟨?_,l.injective,r.injective,l.clear,r.clear,atFiber D.l v.a,atFiber D.r v.b⟩
    rw [T,T,l.bind,r.bind,←map_mul,PureCurve.incl_X,PureCurve.reverse_X,←LaurentPolynomial.T_add]
    simp
  have:=PureMonic.chart D.l
  have:=PureMonic.chart D.r
  have:=PureMonic.chart D.o
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  have:=Algebra.FiniteType.isNoetherianRing ℂ S
  exact ⟨⟨R,S,B,f,g,D,_,_,m,_,PureSerre.table (PureSerre.split v).some,
    (fun x=>PureFiniteLine.principal v.a PureCurve.affine x),(fun x=>PureFiniteLine.principal v.b PureCurve.affine x)⟩⟩

end SharpPeriods.PureThirdKind
