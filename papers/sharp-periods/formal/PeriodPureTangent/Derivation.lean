module

public import PeriodPureTangent.Functions

@[expose] public section

/-! # Kähler evaluation in the tangent direction of a conformal coordinate -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureTangent
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

abbrev F (R:Type)[CommRing R][Algebra ℂ R]:=DeRham.Omega ℂ R 1
abbrev d (a:R):F R:=DeRham.symbol ℂ fun _=>a

variable {x:Point X}(t:x∈O u)

def differential:R→ₗ[ℂ]ℂ where
  toFun a:=D A x (get u a)
  map_add' a b:=by
    rw [get_add];exact deriv_add (regular A h u t a).differentiableAt (regular A h u t b).differentiableAt
  map_smul' c a:=by
    rw [get_smul];exact ((regular A h u t a).differentiableAt.hasDerivAt.const_mul c).deriv

abbrev alg:Algebra R ℂ:=(pt u x t).toRingHom.toAlgebra

omit [IsOpenImmersion u.left] in
theorem tower :letI:=alg u t;IsScalarTower ℂ R ℂ:=by
  let _:=alg u t
  exact .of_algebraMap_eq fun a=>((pt u x t).commutes a).symm

def delta :letI:=alg u t;letI:=tower u t;Derivation ℂ R ℂ:=by
  let _:=alg u t
  have:=tower u t
  refine Derivation.mk' (differential A h u t) fun a b=>?_
  change D A x (get u (a*b))=pt u x t a*D A x (get u b)+pt u x t b*D A x (get u a)
  rw [get_mul]
  change deriv (get u a ∘ A.chart x * get u b ∘ A.chart x) (center A x)=_
  rw [deriv_mul (regular A h u t a).differentiableAt (regular A h u t b).differentiableAt]
  simp only [comp_apply,(A.chart x).right_inv (A.center x),view _ _ t,D,PureLogarithm.center];ring

def evaluation :F R→ₗ[ℂ]ℂ:=by
  let _:=alg u t
  have:=tower u t
  exact ((delta A h u t).liftKaehlerDifferential.comp (PureCurve.differentials ℂ R).toLinearMap).restrictScalars ℂ

theorem term (v:DeRham.Word R 1):evaluation A h u t (DeRham.symbol ℂ v)=D A x (get u (v 0)):=by
  let _:=alg u t
  have:=tower u t
  change (delta A h u t).liftKaehlerDifferential ((PureCurve.differentials ℂ R) _)=_
  rw [PureCurve.linear,Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem times (a:R)(η:F R):evaluation A h u t (a • η)=get u a x*evaluation A h u t η:=by
  let _:=alg u t
  have:=tower u t
  change (delta A h u t).liftKaehlerDifferential ((PureCurve.differentials ℂ R) _)=_
  rw [map_smul,map_smul,view _ _ t];rfl

end SharpPeriods.PureTangent
