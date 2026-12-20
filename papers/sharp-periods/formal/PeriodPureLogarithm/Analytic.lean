module

public import PeriodPureLogarithm.Strict

@[expose] public section

/-! # Calculus of holomorphic germs in conformal coordinates -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

abbrev center (A:Atlas X)(x:X):=(A.chart x).symm x
def D (A:Atlas X)(x:X)(f:X→ℂ):=deriv (f ∘ A.chart x) (center A x)

theorem middle (A:Atlas X)(x:X):center A x∈(A.chart x).source:=(A.chart x).map_target (A.center x)
@[simp] theorem pivot (A:Atlas X)(x:X):A.chart x (center A x)=x:=(A.chart x).right_inv (A.center x)

def Compatible (A B:Atlas X):=∀i j z,z∈domain (A.chart i) (B.chart j)→AnalyticAt ℂ (trans (A.chart i) (B.chart j)) z

variable {B:Atlas X} {i j:X} {z:ℂ} {a b:X→ℂ}

theorem transport (c:Compatible A B)(w:z∈(A.chart i).source)(e:A.chart i z=j)(h:Regular B j a):
    AnalyticAt ℂ (a ∘ A.chart i) z ∧
      deriv (a ∘ A.chart i) z=D B j a * deriv (trans (A.chart i) (B.chart j)) z:=by
  have p:z∈domain (A.chart i) (B.chart j):=⟨w,e.symm ▸ B.center j⟩
  have t:trans (A.chart i) (B.chart j) z=center B j:=congrArg (B.chart j).symm e
  have d:AnalyticAt ℂ (a ∘ B.chart j) (trans (A.chart i) (B.chart j) z):=by rw [t];exact h
  have k:=c _ _ _ p
  have l:=PureSurface.near p a
  refine ⟨(d.comp k).congr l.symm,?_⟩
  rw [l.deriv_eq,deriv_comp _ d.differentiableAt k.differentiableAt,t];rfl

theorem Regular.compatible (h:Regular B x a)(c:Compatible A B):Regular A x a:=
  (transport c (middle A x) (pivot _ _) h).1

theorem regularAt (w:z∈(A.chart i).source)(h:AnalyticAt ℂ (a ∘ A.chart i) z):Regular A (A.chart i z) a:=by
  let x:=A.chart i z
  have p:center A x∈domain (A.chart x) (A.chart i):=by
    refine ⟨middle _ _,?_⟩
    change A.chart x (center A x)∈(A.chart i).target
    rw [pivot];exact (A.chart i).map_source w
  have t:trans (A.chart x) (A.chart i) (center A x)=z:=by
    change (A.chart i).symm (A.chart x (center A x))=z
    rw [pivot];exact (A.chart i).left_inv w
  have d:AnalyticAt ℂ (a ∘ A.chart i) (trans (A.chart x) (A.chart i) (center A x)):=by rw [t];exact h
  exact (d.comp (A.compatible _ _ _ p)).congr (PureSurface.near p a).symm

theorem Regular.near (h:Regular A x a):∀ᶠy in 𝓝 x,Regular A y a:=by
  filter_upwards [(A.chart x).open_target.mem_nhds (A.center x),((A.chart x).symm.continuousAt (A.center x)).eventually h.eventually_analyticAt] with y hy t
  simpa only [(A.chart x).right_inv hy] using regularAt ((A.chart x).map_target hy) t

theorem constant (h:∀ᶠy in 𝓝 x,Regular A y a ∧ Regular A y b ∧ D A y a=D A y b):Same x a b:=by
  refine PurePositive.local_constant (f:=a-b) (A.center x) ?_
  have e:∀ᶠy in 𝓝 (A.chart x (center A x)),Regular A y a ∧ Regular A y b ∧ D A y a=D A y b:=by rwa [pivot]
  filter_upwards [(A.chart x).open_source.mem_nhds (middle _ _),((A.chart x).continuousAt (middle A x)).eventually e] with z hz q
  obtain ⟨l,p⟩:=transport A.compatible hz rfl q.1
  obtain ⟨k,s⟩:=transport A.compatible hz rfl q.2.1
  refine ⟨(l.sub k).differentiableAt,?_⟩
  change deriv (a ∘ A.chart x-b ∘ A.chart x) z=0
  rw [deriv_sub l.differentiableAt k.differentiableAt,p,s,q.2.2,sub_self]

end SharpPeriods.PureLogarithm
