module

public import PeriodPureTangent.Derivation

@[expose] public section

/-! # Analytic densities of algebraic forms -/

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
variable {x:Point X}

abbrev Values (X:Schemes.Space):=Point X→ℂ

def form :F R→ₗ[ℂ]Values X:=LinearMap.pi fun x=>if t:x∈O u then evaluation A h u t else 0

theorem localized (η:F R)(t:x∈O u):form A h u η x=evaluation A h u t η:=by
  rw [form,LinearMap.pi_apply,dite_eq_left t]

theorem letter (v:DeRham.Word R 1)(t:x∈O u):
    form A h u (DeRham.symbol ℂ v) x=D A x (get u (v 0)):=by rw [localized _ _ _ _ t,term]

theorem evaluationD (a:R)(t:x∈O u):form A h u (d a) x=D A x (get u a):=letter A h u _ t

theorem scalar (a:R)(η:F R)(t:x∈O u):form A h u (a • η) x=get u a x*form A h u η x:=by
  rw [localized _ _ _ _ t,localized _ _ _ _ t,times]

theorem window (t:x∈O u):∀ᶠz in 𝓝 (center A x),z∈(A.chart x).source ∧ A.chart x z∈O u:=
  Filter.Eventually.and ((A.chart x).open_source.mem_nhds (middle A x)) (((A.chart x).continuousAt (middle A x)).preimage_mem_nhds
    ((opened u).mem_nhds (by rw [pivot];exact t)))

theorem termAt (a:R)(v:DeRham.Word R 1)(t:x∈O u):
    AnalyticAt ℂ (density A (form A h u (a • DeRham.symbol ℂ v)) x) (center A x):=by
  refine ((regular A h u t a).mul (regular A h u t (v 0)).deriv).congr ?_
  filter_upwards [window A u t] with z k
  rw [density,scalar _ _ _ _ _ k.2,letter _ _ _ _ k.2,mul_assoc]
  exact congrArg _ (derivative k.1 (regular A h u k.2 (v 0)))

theorem analytic (η:F R)(t:x∈O u):AnalyticAt ℂ (density A (form A h u η) x) (center A x):=by
  obtain ⟨v,rfl⟩:=DeRham.symbol_surj ℂ η
  rw [DeRham.project_sum,map_sum]
  have e {I:Type}(s:Finset I)(f:I→Values X):density A (∑j∈s,f j) x=∑j∈s,density A (f j) x:=by
    funext z;simp [density,Finset.sum_mul]
  rw [e]
  exact Finset.analyticAt_sum _ fun j _=>termAt A h u _ _ t

end SharpPeriods.PureTangent
