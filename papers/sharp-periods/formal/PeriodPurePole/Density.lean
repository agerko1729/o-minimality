module

public import PeriodPurePole.Meridian

@[expose] public section

/-! # The transformation rule for coefficients of a differential -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {B:Atlas X}(h:PureLogarithm.Compatible A B) (k:PureLogarithm.Compatible B A)

variable (A) {z:ℂ} (b:X→ℂ){i j:X}

theorem transform (l:z∈domain (A.chart i) (A.chart j)):
    density A b i z=density A b j (trans (A.chart i) (A.chart j) z)*deriv (trans (A.chart i) (A.chart j)) z:=by
  let y:=A.chart i z
  have p:trans (A.chart i) (A.chart j) z∈domain (A.chart j) (A.chart y):=by
    refine ⟨next l,?_⟩
    change A.chart j (trans (A.chart i) (A.chart j) z)∈(A.chart y).target
    rw [same l];exact A.center y
  have t:trans (A.chart i) (A.chart y)=ᶠ[𝓝 z] (trans (A.chart j) (A.chart y)) ∘ trans (A.chart i) (A.chart j):=
    PureSurface.near l (A.chart y).symm
  unfold density jac
  rw [same l,t.deriv_eq,deriv_comp _ (A.compatible _ _ _ p).differentiableAt (A.compatible _ _ _ l).differentiableAt,mul_assoc]

theorem regular (l:z∈(A.chart i).source)(h:AnalyticAt ℂ (density A b i) z):
    AnalyticAt ℂ (density A b (A.chart i z)) (center A (A.chart i z)):=by
  let y:=A.chart i z
  let p:=trans (A.chart y) (A.chart i)
  let a:=center A y
  have q:a∈p.source:=by
    refine ⟨middle _ _,?_⟩
    change A.chart y (center A y)∈(A.chart i).target
    rw [pivot];exact (A.chart i).map_source l
  have e:p a=z:=by
    change (A.chart i).symm (A.chart y (center A y))=_
    rw [pivot];exact (A.chart i).left_inv l
  have t:AnalyticAt ℂ p a:=A.compatible _ _ _ q
  have u:AnalyticAt ℂ (density A b i) (p a):=by rwa [e]
  refine ((u.comp t).mul t.deriv).congr ?_
  filter_upwards [p.open_source.mem_nhds q] with w hw
  exact (transform A b hw).symm

theorem analytic_agreement {a g:ℂ→ℂ}(u:AnalyticAt ℂ a z)(v:AnalyticAt ℂ g z)
    (t:∀ᶠw in 𝓝 z,w≠z→a w=g w):a z=g z:=by
  have e:a=ᶠ[𝓝[≠] z]g:= (eventually_nhdsWithin_iff.mpr t)
  exact tendsto_nhds_unique (u.continuousAt.mono_left nhdsWithin_le_nhds) ((v.continuousAt.mono_left nhdsWithin_le_nhds).congr' e.symm)

def Weak (A:Atlas X)(b v:X→ℂ):=∀x,Simple (density A b x) (center A x) (v x)

end SharpPeriods.PurePole
