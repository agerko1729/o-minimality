module

public import PeriodPureResidueLift.Linear

@[expose] public section

/-! # Local order of a regular algebraic function with finitely many zeros -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureResidueLift
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

variable {x:Point X} {a b:Values X} {c r:ℂ}

def zeros (q:R):Set (Point X):={y∈O u | get u q y=0}

theorem atFiber [Algebra P R][IsScalarTower ℂ P R]{J:Type}[Fintype J](b:Module.Basis J P R)(c:ℂ):
    (zeros u (T R - C c)).Finite:=by
  apply ((finite b c).image (applyAt u)).subset
  rintro _ ⟨⟨z,rfl⟩,v⟩
  rw [see,map_sub,sub_eq_zero] at v
  exact ⟨z,v.trans (z.commutes c),rfl⟩

abbrev log (p q:R):Values X:=fun y=>get u p y*(form A h u (d q) y / get u q y)

theorem computes (p q:R)(t:x∈O u):density A (log A h u p q) x=ᶠ[𝓝 (center A x)]
    fun z=>get u p (A.chart x z)*(deriv (get u q ∘ A.chart x) z/get u q (A.chart x z)):=by
  filter_upwards [window A u t] with z hz
  rw [derivative hz.1 (PureTangent.regular A h u hz.2 q),density,density,log,evaluationD _ _ _ _ hz.2]
  ring

theorem smooth (p q:R)(t:x∈O u)(e:get u q x≠0):
    AnalyticAt ℂ (density A (log A h u p q) x) (center A x):=by
  have a:=PureTangent.regular A h u t p
  have b:=PureTangent.regular A h u t q
  exact (a.mul (b.deriv.div b (by change get u q (A.chart x (center A x))≠0;rwa [pivot]))).congr
    (computes A h u p q t).symm

variable [T1Space (Point X)]

include h in
theorem finite_order (q:R)(t:x∈O u)(k:(zeros u q).Finite):
    ∃n,PurePole.Order (get u q ∘ A.chart x) (center A x) n:=by
  refine PurePole.order (PureTangent.regular A h u t q) fun l=>?_
  have e:∀ᶠy in 𝓝 x,y≠x→get u q y≠0:=by
    have b:x∉zeros u q \ {x}:=fun s=>s.2 rfl
    filter_upwards [k.sdiff.isClosed.isOpen_compl.mem_nhds b,(opened u).mem_nhds t] with y hy h' d w
    exact hy ⟨⟨h',w⟩,d⟩
  have j:∀ᶠz in 𝓝[≠] (center A x),get u q (A.chart x z)≠0:=
    eventually_nhdsWithin_iff.mpr (deleted (A:=A) e)
  obtain ⟨z,hz,q'⟩:=(j.and (l.filter_mono nhdsWithin_le_nhds)).exists
  exact hz q'

omit [T1Space (Point X)] in
theorem pole (p q:R)(t:x∈O u){n:ℕ}(k:PurePole.Order (get u q ∘ A.chart x) (center A x) n):
    Has A (log A h u p q) x (get u p x*n):=by
  obtain ⟨l,b,c⟩:=k.log (PureTangent.regular A h u t p)
  refine ⟨l,b,?_⟩
  filter_upwards [c,computes A h u p q t] with z j e r
  rw [e]
  have l:=j r
  simp only [comp_apply] at l
  rwa [pivot A x] at l

end SharpPeriods.PureResidueLift
