module

public import PeriodPurePole
public import PeriodPureIntrinsic

@[expose] public section

/-! # Holomorphic evaluation of regular functions in an algebraic atlas -/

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

abbrev O:=range (applyAt u)
def pt (x:Point X)(t:x∈O u):Character R:=t.choose
omit [IsOpenImmersion u.left] in
theorem puts (x:Point X)(t:x∈O u):applyAt u (pt u x t)=x:=t.choose_spec

def get (a:R)(x:Point X):ℂ:=if t:x∈O u then pt u x t a else 0

omit [IsOpenImmersion u.left] in
theorem view (a:R){x:Point X}(t:x∈O u):get u a x=pt u x t a:=dite_eq_left t

theorem opened :IsOpen (O u):=(chart_embedding u).isOpen_range

@[simp] theorem see (a:R)(p:Character R):get u a (applyAt u p)=p a:=by
  have t:applyAt u p∈O u:=⟨p,rfl⟩
  rw [view _ _ t,(chart_embedding u).injective (puts _ _ t)]

variable {x:Point X} (t:x∈O u)
include t h in
theorem regular (a:R):Regular A x (get u a):=by
  obtain ⟨B,_,_,s,_,r,v,l⟩:=h x
  let z:=center A x
  have p:=l z (middle _ _)
  have k:applyAt s (v z)∈O u:=by rw [p.1,pivot];exact t
  obtain ⟨d,b,n,m,q⟩:=PureCharts.rational s u a (v z) k
  refine ((p.2.2 b).div ((p.2.2 d).pow n) (pow_ne_zero _ m)).congr ?_
  have j:∀ᶠw in 𝓝 z,A.chart x w∈O u:=((A.chart x).continuousAt (middle A x)).preimage_mem_nhds
    ((opened u).mem_nhds (by rw [pivot];exact t))
  filter_upwards [j,(A.chart x).open_source.mem_nhds (middle A x),(p.2.2 d).continuousAt.eventually_ne m] with w u' y e
  change v w b/(v w d)^n=get u a (A.chart x w)
  rw [view _ _ u']
  exact (q _ _ e ((l _ y).1.trans (puts _ _ u').symm)).symm

omit [IsOpenImmersion u.left] in
theorem get_add (a b:R):get u (a+b)=get u a+get u b:=by
  funext y;by_cases l:y∈O u <;>simp [get,l]

omit [IsOpenImmersion u.left] in
theorem get_smul (a:R)(b:ℂ):get u (b • a)=b • get u a:=by
  funext y;by_cases l:y∈O u <;>simp [get,l]

omit [IsOpenImmersion u.left] in
theorem get_mul (a b:R):get u (a*b)=get u a*get u b:=by
  funext y;by_cases l:y∈O u <;>simp [get,l]

end SharpPeriods.PureTangent
