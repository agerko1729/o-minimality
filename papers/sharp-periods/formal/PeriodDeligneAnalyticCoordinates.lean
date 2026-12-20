module

public import PeriodDeligneOpenCurveStrata

@[expose] public section

/-! # Inverse coordinates of algebraic curve charts are holomorphic on probes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAnalyticCoordinates
open CategoryTheory AlgebraicGeometry Schemes Filter
open scoped Schemes AlgebraicGeometry Topology
open PureCharts (SpaceOf)
open ProperPrimitives (At)
open AlgebraicBundle (Op Probe)
open PureLogarithm (Regular coord branch Log)
open RelativeBetti.DiscMonodromy (enter)
variable {X:Space} {x:Point X} {A:PureDisk.Atlas (SpaceOf X)}
theorem factor {Y Z:Space} (f:Y⟶X) (g:Z⟶X) [IsOpenImmersion f.left]
    (t:range g.left⊆range f.left) : ∃ v:Z⟶Y,v≫f=g := by
  let v:=IsOpenImmersion.lift f.left g.left t
  have e:v≫f.left=g.left:=IsOpenImmersion.lift_fac ..
  exact ⟨Over.homMk v (by rw [←f.w,←Category.assoc,e,g.w]),Over.OverMorphism.ext e⟩

theorem inverse {c:PureCharts.Chart X} (h:PureCharts.Valid c) (a:x∈c.target) : At c.symm x := by
  obtain ⟨R,_,_,u,_,r,v,h⟩:=h
  have p (y:Point X) (b:y∈c.target):applyAt u (v (c.symm y))=y :=
    (h _ (c.map_target b)).1.trans (c.right_inv b)
  have t:origin x∈u.left.opensRange := ⟨origin (specMap (v (c.symm x))),congrArg origin (p x a)⟩
  obtain ⟨W,w,s⟩:=Op.neighborhood _ _ t
  have g:range (enter W).left⊆range u.left:=(Chart.support_open_eq _ _).subset.trans s
  obtain ⟨f,e⟩:=factor u (enter W) g
  let m:=algebraMapOf f
  intro n q z y k
  have a':q z∈Op.locus W:=k.symm ▸ w
  refine (y.analytic W a' (m r)).congr ?_
  filter_upwards [y.continuous.eventually ((Op.open_locus W).mem_nhds a'),
    y.continuous.eventually (c.open_target.mem_nhds (k.symm ▸ a))] with j hj hj'
  obtain ⟨b,hb⟩:=(Op.range_point W).superset hj
  have d:b.comp m=v (c.symm (q j)) := by
    apply spec_inj
    apply along_inj u
    change specMap (b.comp m)≫u=applyAt u (v (c.symm (q j)))
    rw [spec_comp,show specMap m=f from spec_recover _,Category.assoc,e,p _ hj']
    exact hb
  change Op.value W _ (q j)=c.symm (q j)
  conv_lhs => rw [←hb,Op.value_eq _ _ (Op.mem _ _),Op.char_point]
  exact (DFunLike.congr_fun d r).trans (h _ (c.map_target hj')).2.1

theorem regular (h:PureCharts.Algebraic A) {a:Point X→ℂ} (r:Regular A x a) : At a x := by
  intro n v z t s
  let c:=A.chart x
  have g:=inverse (h x) (A.center x) v z t s
  refine (r.comp_of_eq g (congrArg c.symm s)).congr ?_
  filter_upwards [t.continuous.eventually (c.open_target.mem_nhds (s.symm ▸ A.center x))] with y hy
  exact congrArg a (c.right_inv hy)

theorem coordinate (h:PureCharts.Algebraic A) : At (coord A x) x :=
    fun _ _ t s => (inverse (h x) (A.center x) _ _ t s).sub analyticAt_const

def Claims:=∀{X:Space} {x:Point X} {A:PureDisk.Atlas (SpaceOf X)},PureCharts.Algebraic A →
    At (coord A x) x ∧ ∀ a,Regular A x a → At a x
theorem verified : Claims:=fun h=>⟨coordinate h,fun _ => regular h⟩

end SharpPeriods.DeligneAnalyticCoordinates
