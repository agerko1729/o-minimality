module

public import PeriodPurePrincipal

@[expose] public section

/-! # Rational forms with specified simple poles -/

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

variable {u} (s:Fraction u)
def good :Set (Point X):={x∈O u | get u s.q x≠0}

theorem opens [T1Space (Point X)]:IsOpen (good s):=by
  rw [show good s=O u \ zeros u s.q by ext;simp only [good,zeros,Set.mem_sdiff,mem_ofPred_eq];tauto]
  exact (opened u).sdiff s.finite.isClosed

theorem near_good [T1Space (Point X)](t:x∈O u):∀ᶠy in 𝓝 x,y≠x→y∈good s:=by
  filter_upwards [(opened u).mem_nhds t,s.nonzero t] with y hy p w
  exact ⟨hy,p w⟩

def built (a:Values X):=∀x∈good s,a x=s.values A h x

theorem local_analytic [T1Space (Point X)]{a:Values X}(k:built A h s a)(w:x∈good s):
    AnalyticAt ℂ (density A a x) (center A x):=by
  refine (s.analytic A h w.1 w.2).congr ?_
  have d:good s∈𝓝 (A.chart x (center A x)):=by rw [pivot];exact (opens s).mem_nhds w
  filter_upwards [((A.chart x).continuousAt (middle A x)).preimage_mem_nhds d] with z hz
  rw [density,density,k _ hz]

variable (s:Fraction D.l)(t:Fraction D.r)

def candidate:Values X:=fun x=>if x∈good s then s.values A h x else t.values A h x

theorem adapted (k:Agrees D s t 0):built A h s (candidate A h D s t) ∧ built A h t (candidate A h D s t):=by
  refine ⟨fun x v=>ite_eq_left v,fun x w=>?_⟩
  unfold candidate
  split
  next q=>
    have d:x∈O D.o:=by rw [overlap];exact ⟨q.1,w.1⟩
    have e:=k.read A h d q.2 w.2
    rwa [map_zero,Pi.zero_apply,sub_eq_zero] at e
  rfl

def AlgebraicForm (b:Values X):=∃s t,Agrees D s t 0 ∧ built A h s b ∧ built A h t b

theorem construct [T1Space (Point X)]{M:Finset (Point X)}{v:Values X}
    (p:Lifts A h D v 0)(w:∀x∉M,v x=0):∃b,AlgebraicForm A h D b ∧ LogForm A M b v:=by
  obtain ⟨s,t,k,l,r⟩:=p
  let a:=candidate A h D s t
  obtain ⟨j,q⟩:=adapted A h D s t k
  have v':PurePole.Weak A a v:=by
    intro x
    rcases covered D x with z|z
    · exact (l _ z).congr ((near_good s z).mono fun y hy e=>(j y (hy e)).symm)
    exact (r _ z).congr ((near_good t z).mono fun y hy e=>(q y (hy e)).symm)
  obtain ⟨b,c,e⟩:=PurePole.remove (X:=SpaceOf X) (M:=M) v' w
  let f:=fun x=>if x∈M then a x else b x
  have i (x) (p:AnalyticAt ℂ (density A a x) (center A x)):f x=a x:=by
    unfold f;split
    · rfl
    next z=>exact e x z p
  refine ⟨f,⟨s,t,k,fun x y=>(i x (local_analytic A h s j y)).trans (j x y),
    fun x y=>(i x (local_analytic A h t q y)).trans (q x y)⟩,w,fun x=>?_⟩
  obtain ⟨u',p',j'⟩:=c.2 x
  refine ⟨u',p',?_⟩
  filter_upwards [j'] with z hz l
  rw [density,show f (A.chart x z)=b (A.chart x z) from ite_eq_right l]
  exact hz l

end SharpPeriods.PureThirdKind
