module

public import PeriodPureLogOrder.Divisor

@[expose] public section

/-! # Matching logarithmic forms on the affine covering -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLogOrder
open PureValuation
open PureResidueLift (Has)
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

variable (v:Character R)
local notation "x₀" => applyAt u v
local notation "z₀" => center A (applyAt u v)

variable {v}(r:Jet v)
local notation "T" => form A h u
local notation "G" => pull A u v

open PurePole (Order)
local notation "L" => locus A h u (v:=v)

open PureThirdKind (Presentation built AlgebraicForm)
open PurePrincipal (Fraction Agrees)
variable [T1Space (Point X)]

open PureThirdKind
variable (E:Presentation X)(M:Finset (Point X))(a:Values X)
variable (s:Fraction E.D.l)(t:Fraction E.D.r)

def Section := Agrees E.D s t 0 ∧ Residues s a ∧ Residues t a

theorem parts {b:Values X}(k:Section E a s t)(j:built A h s b)(q:built A h t b):PurePole.Weak A b a:=by
  intro x
  rcases PurePrincipal.covered E.D x with z|z
  · have l:=(comparison A h E.D.l s a E.first).mp k.2.1
    exact (l _ z).congr ((near_good s z).mono fun y hy e=>(j y (hy e)).symm)
  have l:=(comparison A h E.D.r t a E.second).mp k.2.2
  exact (l _ z).congr ((near_good t z).mono fun y hy e=>(q y (hy e)).symm)

theorem realize (w:∀x∉M,a x=0)(k:Section E a s t):
    ∃b, built A h s b ∧ built A h t b ∧ LogForm A M b a:=by
  let d:=candidate A h E.D s t
  obtain ⟨j,q⟩:=adapted A h E.D s t k.1
  obtain ⟨b,c,e⟩:=PurePole.remove (X:=SpaceOf X) (M:=M) (parts A h E a s t k j q) w
  let f:=fun x=>if x∈M then d x else b x
  have i (x) (p:AnalyticAt ℂ (density A d x) (center A x)):f x=d x:=by
    unfold f;split
    · rfl
    next z=>exact e x z p
  refine ⟨f,fun x y=>(i x (local_analytic A h s j y)).trans (j x y),
    fun x y=>(i x (local_analytic A h t q y)).trans (q x y),w,fun x=>?_⟩
  obtain ⟨u',p',j'⟩:=c.2 x
  refine ⟨u',p',?_⟩
  filter_upwards [j'] with z hz l
  rw [density,show f (A.chart x z)=b (A.chart x z) from ite_eq_right l]
  exact hz l

theorem sections (w:∀x∉M,a x=0): (∃s t,Section E a s t) ↔ Result A h E M a:=by
  constructor
  · rintro ⟨s,t,k⟩
    obtain ⟨b,l,m,p⟩:=realize A h E M a s t w k
    exact ⟨b,⟨s,t,k.1,l,m⟩,p⟩
  rintro ⟨_,⟨s,t,p,i,j⟩,l⟩
  exact ⟨s,t,p,residues A h E.D.l s E.first l i,residues A h E.D.r t E.second l j⟩

end SharpPeriods.PureLogOrder
