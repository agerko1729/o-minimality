module

public import PeriodBoundaryLogarithms.Derivative
public import PeriodDeligneLinePeriods.Reading

@[expose] public section

/-!
# Logarithmic unit periods on the relative Betti lattice
-/

namespace SharpPeriods.BoundaryLogarithms

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

/-!
## Analytic quotients in a chart of any compactification
-/

section d76germs

open scoped Classical
open PathCocycles (Arc param increment Logs)
open PureMarks (W)
open PureGerms (Near)
open Cycles.Chains (Simp)
open PureDisk (Atlas delta)
open PureCup (Raw)
open PureLogarithm (center pivot middle Regular Integral Log D density)
open Schemes (affine Point along specMap Character applyAt)
open scoped Schemes AffineRings
open PurePunctured (Compactification)
open PureCharts (SpaceOf)
variable {R:Type}[CommRing R][Algebra ℂ R] (T:Compactification (affine R))
local notation "Ambient" => SpaceOf (Compactification.X T)
local notation "A" => Compactification.atlas T
local notation "U" => W (X:=Ambient) (Compactification.Z T)

abbrev char (y:Ambient)(hy:y∈U):Character R:=(Schemes.affineHomeo R).symm (T.points.symm ⟨y,hy⟩)
theorem atChar (y:Ambient)(hy:y∈U):applyAt T.i (char T y hy)=y:=by
  change along T.i (Schemes.affineHomeo R ((Schemes.affineHomeo R).symm _))=_
  rw [Homeomorph.apply_symm_apply]
  exact congrArg Subtype.val (T.points.apply_symm_apply ⟨y,hy⟩)

def evaluate (s:R)(y:Ambient):ℂ:=if v:y∈U then char T y v s else 0
theorem value (s:R)(y:Point (affine R)):evaluate T s (along T.i y)=(Schemes.affineHomeo R).symm y s:=by
  have k:along T.i y∈U:=(T.points y).prop
  unfold evaluate
  rw [dite_eq_left k]
  change (Schemes.affineHomeo R).symm (T.points.symm (T.points y)) s=_
  rw [Homeomorph.symm_apply_apply]

attribute [local instance] PureOpen.separated_curve
variable (x:SpaceOf T.X)
include x
local notation "c" => Atlas.chart A x
local notation "z" => center A x

theorem puncture:∀ᶠw in 𝓝 z,w≠z → c w∈U:=by
  have h:x∈W (X:=Ambient) (T.Z.erase x):=fun g=>(Finset.mem_erase.mp g).1 rfl
  have k:c z∈W (X:=Ambient) (T.Z.erase x):=by rwa [pivot]
  filter_upwards [(c).open_source.mem_nhds (middle ..),
    ((c).continuousAt (middle ..)).preimage_mem_nhds ((PureMarks.opens _).mem_nhds k)] with w a b d
  have e:c w≠x:=fun t=>d (((c).left_inv a).symm.trans (congrArg (c).symm t))
  exact fun t=>b (Finset.mem_erase.mpr ⟨e,t⟩)

theorem chart (s:R)(w:ℂ)(h:w∈(c).source)(t:c w∈U):
    ∃a b:ℂ→ℂ,AnalyticOnNhd ℂ a (c).source ∧ AnalyticOnNhd ℂ b (c).source ∧ b w≠0 ∧
      ∀y∈(c).source,c y∈U → b y≠0 → evaluate T s (c y)=a y/b y:=by
  obtain ⟨S,_,_,f,_,r,v,hv⟩:=T.algebraic x
  have j:=((hv w h).1).trans (atChar T _ t).symm
  obtain ⟨d,a,n,q,l⟩:=PureCharts.rational f T.i s (v w) ⟨_,j.symm⟩
  refine ⟨fun y=>v y a*v y d,fun y=>(v y d)^n*v y d,fun y hy=>((hv y hy).2.2 a).mul ((hv y hy).2.2 d),
    fun y hy=>(((hv y hy).2.2 d).pow n).mul ((hv y hy).2.2 d),mul_ne_zero (pow_ne_zero _ q) q,?_⟩
  intro y hy p e
  have k:v y d≠0:=right_ne_zero_of_mul e
  change evaluate T s (c y)=(v y a*v y d)/((v y d)^n*v y d)
  rw [mul_div_mul_right _ _ k,evaluate,dite_eq_left p]
  exact l (v y) _ k (((hv y hy).1).trans (atChar T _ p).symm)

end d76germs

/-!
## Nonzero unit values force two nonzero analytic germs across each missing point
-/

section d76inf

open scoped Classical
open PathCocycles (Arc param increment Logs)
open PureMarks (W)
open PureGerms (Near)
open Cycles.Chains (Simp)
open PureDisk (Atlas delta)
open PureCup (Raw)
open PureLogarithm (center pivot middle Regular Integral Log D density)
open Schemes (affine Point along specMap Character applyAt)
open scoped Schemes AffineRings
open PurePunctured (Compactification)
open PureCharts (SpaceOf)
variable {R:Type}[CommRing R][Algebra ℂ R] (T:Compactification (affine R))
local notation "Ambient" => SpaceOf (Compactification.X T)
local notation "A" => Compactification.atlas T
local notation "U" => W (X:=Ambient) (Compactification.Z T)

variable (u:Rˣ)
local notation "f" => evaluate T (u:R)
theorem not_zero {x:Ambient}(h:x∈U):f x≠0:=by
  rw [evaluate,dite_eq_left h]
  exact (u.isUnit.map _).ne_zero

attribute [local instance] PureOpen.separated_curve
theorem holomorphic:UnitOn A T.Z f:=by
  intro x hx
  let c:=(A).chart x
  let z:=center A x
  have t:z∈c.source:=middle ..
  have p:c z∈U:=by rwa [show c z=x from pivot ..]
  obtain ⟨a,b,r,s,m,l⟩:=chart T x (u:R) z t p
  refine ⟨((r _ t).div (s _ t) m).congr ?_,not_zero T u hx⟩
  filter_upwards [c.open_source.mem_nhds t,(s _ t).continuousAt.eventually_ne m,
    (c.continuousAt t).preimage_mem_nhds ((PureMarks.opens _).mem_nhds p)] with y h q y'
  exact (l y h y' q).symm

theorem meromorphic:AtInfinity A T.Z f:=by
  intro x _
  let c:=(A).chart x
  let z:=center A x
  have t:z∈c.source:=middle ..
  obtain ⟨r,hr,h⟩:=Metric.mem_nhds_iff.mp (c.open_source.mem_nhds t)
  have k:∀ᶠw in 𝓝[≠] z,w∈Metric.ball z r ∧ c w∈U:=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr),
      (puncture T x).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw v n
    exact ⟨hw,v n⟩
  obtain ⟨w,hw,v⟩:=k.exists
  obtain ⟨a,b,j,l,q,u'⟩:=chart T x (u:R) w (h hw) v
  have e (g:ℂ→ℂ)(hg:AnalyticOnNhd ℂ g c.source)(ng:g w≠0):¬g=ᶠ[𝓝 z]0:=
    fun d=>ng ((hg.mono h).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) d hw)
  have a':a w≠0:=fun he=>not_zero T u v (by rw [u' w (h hw) v q,he,zero_div])
  refine ⟨a,b,j _ t,l _ t,e a j a',e b l q,?_⟩
  filter_upwards [c.open_source.mem_nhds t,puncture T x] with y hy z' b' c'
  exact u' y hy (z' b') c'

theorem log:Log A T.Z (raw f):=logarithmic (holomorphic T u) (meromorphic T u)

end d76inf

/-!
## Logarithmic unit periods on the relative Betti lattice
-/

section d76period

open scoped Classical
open PathCocycles (Arc param increment Logs)
open PureMarks (W)
open PureGerms (Near)
open Cycles.Chains (Simp)
open PureDisk (Atlas delta)
open PureCup (Raw)
open PureLogarithm (center pivot middle Regular Integral Log D density)
open Schemes (affine Point along specMap Character applyAt)
open scoped Schemes AffineRings
open PurePunctured (Compactification)
open PureCharts (SpaceOf)
variable {R:Type}[CommRing R][Algebra ℂ R] (T:Compactification (affine R))
local notation "Ambient" => SpaceOf (Compactification.X T)
local notation "A" => Compactification.atlas T
local notation "U" => W (X:=Ambient) (Compactification.Z T)
open DeligneMarked (Mark)
open Cycles.Transport (pair)
open PathHomology (Cocycle)
open PathCocycles (dlog)
variable {M:Mark (affine R)} (m:M.Finite)(u:Rˣ)

def unitValue:C(Point (affine R),ℂ):=⟨fun x=>(Schemes.affineHomeo R).symm x (u:R),
  (AffineRings.continuous_eval _).comp (Schemes.affineHomeo R).symm.continuous⟩

include T m in
theorem compatible:Cocycle (pair M) (dlog (unitValue u)):=by
  have e:=PathCocycles.dlog_closed (unitValue u) (fun x=>(u.isUnit.map ((Schemes.affineHomeo R).symm x)).ne_zero)
  have:=T.discrete m
  refine ⟨e,?_⟩
  change ∀p:Arc M,_
  intro p
  have h:p=ContinuousMap.const unitInterval (p 0):=ContinuousMap.ext fun _=>PreconnectedSpace.constant inferInstance p.continuous
  rw [h]
  exact e.const (p 0).val

abbrev period:=PathHomology.period (pair M) ℂ (compatible T m u)
abbrev reads:=PureRelative.Reads (X:=Ambient) (Y:=SpaceOf (affine R)) M T.points (raw (evaluate T (u:R))) (period T m u)

theorem realizes:reads T m u:=by
  have e:PureRelative.take (X:=Ambient) (Y:=SpaceOf (affine R)) T.points (raw (evaluate T (u:R)))=
      fun σ=>dlog (unitValue u) (σ.comp param):=by
    funext σ
    exact edge _ ((unitValue u).comp (σ.comp param)) (fun t=>value T (u:R) (σ (param t)))
  intro c z h
  rw [e]
  exact (DeligneLinePeriods.arc_period M _ (compatible T m u) h).symm

theorem hodge:period T m u∈(T.degreeOne m).F 1:=by
  rw [T.H m]
  change period T m u∈T.flag M
  exact ⟨_,realizes T m u,log T u⟩

def Result:Prop:=reads T m u ∧ Log A T.Z (raw (evaluate T (u:R))) ∧ period T m u∈(T.degreeOne m).F 1
  ∧ ∀x:Ambient,∃n:ℤ,(x∈U→n=0) ∧ PureLogarithm.Simple A T.Z (coeff A (evaluate T (u:R))) x n

theorem result:Result T m u:=⟨realizes T m u,log T u,hodge T m u,point (holomorphic T u) (meromorphic T u)⟩

def Claims:Prop:=∀{R:Type}[CommRing R][Algebra ℂ R](T:Compactification (affine R))
  {M:Mark (affine R)}(m:M.Finite)(u:Rˣ),Result T m u

theorem verified:Claims:=@result

end d76period

end
end SharpPeriods.BoundaryLogarithms
