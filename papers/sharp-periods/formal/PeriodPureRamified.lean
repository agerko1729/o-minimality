module

public import PeriodPureRamified.Pullback

@[expose] public section

/-! # Functoriality on algebraic open curves with ramification -/

noncomputable section
open Set CategoryTheory Function Filter AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureRamified
open PureMeridian PureLogarithm PureCup PureDisk PureGerms PureMarks PurePole
open PureCharts (SpaceOf Algebraic)
open Schemes
open scoped Schemes
variable {X Y:Schemes.Space}(f:X⟶Y){A:Atlas (SpaceOf X)}{B:Atlas (SpaceOf Y)}

abbrev points:C(SpaceOf X,SpaceOf Y):=⟨along f,continuous_along f⟩

theorem morphism (k:Algebraic A)(l:Algebraic B):Holomorphic A B (points f):=by
  intro x
  let p:=points f
  obtain ⟨R,_,_,u,_,r,v,hv⟩:=k x
  obtain ⟨S,_,_,t,_,s,w,hw⟩:=l (p x)
  let g:=transition A B p x
  let z:=center A x
  have n:∀ᶠy in 𝓝 z, y∈(A.chart x).source ∧ p (A.chart x y)∈(B.chart (p x)).target:=
    Filter.Eventually.and ((A.chart x).open_source.mem_nhds (middle A x)) (window A B p x)
  have j:∀ᶠy in 𝓝 z, applyAt (u ≫ f) (v y)=applyAt t (w (g y)) ∧ w (g y) s=g y:=by
    filter_upwards [n] with y hy
    have a:applyAt (u ≫ f) (v y)=p (applyAt u (v y)):=(Category.assoc ..).symm
    have b:=hw (g y) ((B.chart (p x)).map_target hy.2)
    refine ⟨?_,b.2.1⟩
    rw [a,(hv y hy.1).1,b.1]
    exact ((B.chart _).right_inv hy.2).symm
  obtain ⟨b,a,q,hn,ek⟩:=PureCharts.rational (u ≫ f) t s (v z) ⟨_,j.self_of_nhds.1.symm⟩
  have d:=(hv z (middle A x)).2.2
  refine ((d a).div ((d b).pow q) (pow_ne_zero q hn)).congr ?_
  filter_upwards [j,(d b).continuousAt.eventually_ne hn] with y hy hb
  exact (ek (v y) (w (g y)) hb hy.1).symm.trans hy.2

end SharpPeriods.PureRamified
end

noncomputable section
open Set CategoryTheory Function Filter AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureRamified
open PureMeridian PureLogarithm PureCup PureDisk PureGerms PureMarks PurePole
open PureCharts (SpaceOf Algebraic)
open Schemes
open scoped Schemes
variable {X Y:Schemes.Space}(f:X⟶Y){A:Atlas (SpaceOf X)}{B:Atlas (SpaceOf Y)}

def Conclusion (M:Finset (Point X))(N:Finset (Point Y))
    (m:MapsTo (points f) (W (X:=SpaceOf X) M) (W (X:=SpaceOf Y) N))
    (S:System A M)(T:System B N):=
  Holomorphic A B (points f) ∧
  (∀v:Raw (SpaceOf Y) 1,Log B N v → Log A M (PureLocal.pull (points f) v)) ∧
  (PureLogarithm.flag B N).map (map m) ≤ PureLogarithm.flag A M ∧
  (∀x,along f x∈N → ∃n,0<n ∧ Order (coordinate A B (points f) x) (center A x) n) ∧
  ∀u,Law m S T u

structure Claims :Prop where
  curves :∀{X Y:Schemes.Space}[PureIntrinsic.Projective X][PureIntrinsic.Projective Y]
    [AlgebraicGeometry.IsIntegral Y.left][SmoothOfRelativeDimension 1 Y.hom]
    (f:X⟶Y) {A:Atlas (SpaceOf X)}{B:Atlas (SpaceOf Y)},Algebraic A → Algebraic B →
    ∀(M:Finset (Point X))(N:Finset (Point Y))
    (m:MapsTo (points f) (W (X:=SpaceOf X) M) (W (X:=SpaceOf Y) N))
    (S:System A M)(T:System B N),Conclusion f M N m S T

attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve
theorem verified :Claims where
  curves f _ _ k l _ _ m S T:=by
    have r:=morphism f k l
    exact ⟨r,fun _=>pull r m,flag r m,fun _=>exists_order r m,fun u=>law r m S T u (PureOpen.complete l T)⟩

end SharpPeriods.PureRamified
