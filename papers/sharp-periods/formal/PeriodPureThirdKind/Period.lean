module

public import PeriodPureThirdKind.Projective

@[expose] public section

/-! # Algebraic realization of prescribed meridian periods -/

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

variable [T2Space (Point X)][CompactSpace (Point X)]
variable (E:Presentation X)(M:Finset (Point X))

def Result (v:Values X):=∃b,AlgebraicForm A h E.D b ∧LogForm A M b v

theorem prescribed (v:Values X)(t:∀x∉M,v x=0):Result A h E M v↔∑x∈M,v x=0:=by
  have:T2Space (SpaceOf X):=inferInstanceAs (T2Space (Point X))
  have:CompactSpace (SpaceOf X):=inferInstanceAs (CompactSpace (Point X))
  constructor
  · rintro ⟨b,_,k⟩
    let S:=(PureMarks.select A M).some
    obtain ⟨u,_,_,w⟩:=simple S k
    have j:=PureResidues.total S u
    simp only [w,←Finset.sum_mul,Finset.sum_coe_sort] at j
    exact (mul_eq_zero.mp j).resolve_right PureMeridian.Disk.unitPeriod_ne_zero
  intro q
  exact construct A h E.D ((criterion A h E.D E.model E.data.differentials M v t).mpr q) t

abbrev Value (M:Finset (Point X)):=M→ℂ
def coefficients (v:Value M):Values X:=fun x=>if k:x∈M then v ⟨x,k⟩/PureMeridian.Disk.unitPeriod else 0

def Represents (y:PureMarks.H (X:=SpaceOf X) M)(v:Values X):=
  ∃b,AlgebraicForm A h E.D b ∧LogForm A M b v ∧
    ∃f:PureCup.Raw (SpaceOf X) 1,PureMarks.ReadsIn (X:=SpaceOf X) M f y ∧ PureLogarithm.Integral A M b f

theorem realize (S:PureMarks.System A M)(v:Value M)(t:∑i,v i=0):
    ∃y∈flag A M,S.periods y=v ∧ Represents A h E M y (coefficients M v):=by
  have:T2Space (SpaceOf X):=inferInstanceAs (T2Space (Point X))
  let a:=coefficients M v
  have w:∀x∉M,a x=0:=fun _ k=>dite_eq_right k
  have e (i:M):a i=v i/PureMeridian.Disk.unitPeriod:=dite_eq_left i.prop
  have q:∑i∈M,a i=0:=by rw [←Finset.sum_coe_sort];simp only [e,←Finset.sum_div,t,zero_div]
  obtain ⟨b,l,m⟩:=(prescribed A h E M a w).mpr q
  obtain ⟨u,r,j,k⟩:=simple S m
  refine ⟨u,r,funext fun i=>?_,b,l,m,j⟩
  rw [k,e,div_mul_cancel₀ _ PureMeridian.Disk.unitPeriod_ne_zero]

end SharpPeriods.PureThirdKind
