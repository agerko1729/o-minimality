module

public import PeriodPureCharts.Rational

@[expose] public section

/-! # Algebraic charts of complex dimension one and their period functions -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureCharts
open AlgebraicBundleSheet AlgebraicBundleLine Schemes
open scoped AffineRings Schemes
variable {X:Space} {R S J:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Fintype J]

open PureCup PureDisk

def cm (u:affine R⟶X) : C(PureLocal.points R,DeligneCech.points X):=⟨applyAt u,continuous_applyAt u⟩

variable [Unique J] (D:Sheet ℂ R J) (u:affine R⟶X) [IsOpenImmersion u.left]

abbrev parameter := D.frame.x default

omit [Fintype J] in
theorem values (v:Character R) : coords D v=fun _=>v (parameter D) :=
  funext fun i=>congrArg (v ∘ D.frame.x) (Subsingleton.elim i default)

theorem coordinate : IsLocalHomeomorph (fun v:Character R=>v (parameter D)) :=
  (Homeomorph.piUnique (fun _:J=>ℂ)).isLocalHomeomorph.comp (local_homeo D)

omit [Unique J] in
theorem constantVec (z:ℂ) : AnalyticAt ℂ (fun w:ℂ=>fun _:J=>w) z :=
  AnalyticAt.pi fun _=>analyticAt_id

theorem evaluate {v:ℂ→Character R} {z:ℂ} (hv:ContinuousAt v z)
    (t:∀ᶠw in 𝓝 z,v w (parameter D)=w) (r:R) : AnalyticAt ℂ (fun w=>v w r) z := by
  obtain ⟨A⟩:=inverse D (v z)
  have h:=A.analytic r
  rw [values,t.self_of_nhds] at h
  refine (h.comp (constantVec (J:=J) z)).congr ?_
  filter_upwards [hv.eventually A.left,t] with w hw ew
  rw [values,ew] at hw
  exact congrArg (fun a:Character R=>a r) hw

theorem model (y:Character R) : ∃c:Chart X,applyAt u y∈c.target ∧
    ∃v:ℂ→Character R,Models u (parameter D) c v := by
  obtain ⟨a,ha,ea⟩:=coordinate D y
  obtain ⟨b,hb,eb⟩:=(chart_embedding u).isLocalHomeomorph y
  let c:=a.symm.trans b
  have h:applyAt u y∈c.target:=by
    rw [eb]
    refine ⟨b.map_source hb,?_⟩
    change b.symm (b y)∈a.source
    rwa [b.left_inv hb]
  refine ⟨c,h,a.symm,fun z hz=>?_⟩
  have p (w:ℂ) (hw:w∈a.target) : (a.symm w) (parameter D)=w:=
    (congrFun ea _).trans (a.right_inv hw)
  exact ⟨congrFun eb _,p z hz.1,evaluate D (a.symm.continuousAt hz.1)
    (Filter.mem_of_superset (a.open_target.mem_nhds hz.1) p)⟩

def Fits (c:Chart X) (x:Point X) (f:Raw (DeligneCech.points X) 1) :=
  ∃a:Point X→ℂ,AnalyticAt ℂ (a ∘ c) (c.symm x) ∧ ∃ U∈𝓝 x,Pulls f a U

theorem fits (y:Character R) {c:Chart X} {v:ℂ→Character R} (h:Models u (parameter D) c v)
    (hx:applyAt u y∈c.target) {f:Raw (DeligneCech.points X) 1} {η:DeRham.Omega ℂ R 1}
    (e:PureLocal.Germ D (PureLocal.pull (cm u) f) η y) : Fits c (applyAt u y) f := by
  obtain ⟨g,U,hu,t,k⟩:=e
  let b:=applyAt u
  have hb:=chart_embedding u
  have : Nonempty (Character R):=⟨y⟩
  let a:=g ∘ coords D ∘ invFun b
  have eq (w:Character R) : a (b w)=g (coords D w):=congrArg (g ∘ coords D) (leftInverse_invFun hb.injective w)
  let z:=c.symm (b y)
  have hz:=c.map_target hx
  have zy:v z=y:=hb.injective ((h z hz).1.trans (c.right_inv hx))
  have key (w:ℂ) (hw:w∈c.source) : coords D (v w)=fun _=>w:=by rw [values,(h w hw).2.1]
  have az : AnalyticAt ℂ g (fun _=>z) := by
    rw [←key z hz,zy]
    exact (t y (mem_of_mem_nhds hu)).1
  refine ⟨a,(az.comp (constantVec (J:=J) z)).congr ?_,_,hb.isOpenMap.image_mem_nhds hu,?_⟩
  · filter_upwards [c.open_source.mem_nhds hz] with w hw
    change g (fun _=>w)=a (c w)
    rw [←(h w hw).1,eq,key w hw]
  intro σ hσ
  obtain ⟨τ,hτ,rfl⟩:=PureLocal.lift_edge (p:=cm u) hb.isEmbedding hσ
  have w:=k τ hτ
  change f ((cm u).comp τ)=a (b (τ (.single 1)))-a (b (τ (.single 0)))
  rw [eq,eq]
  exact w

end SharpPeriods.PureCharts
