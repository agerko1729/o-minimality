module

public import PeriodPureOpen

@[expose] public section

/-! # Analytic order of a map at a puncture -/

noncomputable section
open Set CategoryTheory Function Filter
open scoped Classical Topology
namespace SharpPeriods.PureRamified
open PureMeridian PureLogarithm PureCup PureDisk PureGerms PureMarks PurePole
variable {X Y:TopCat.{0}}(A:Atlas X)(B:Atlas Y)(p:C(X,Y))(x:X)

abbrev transition:ℂ→ℂ:=(B.chart (p x)).symm ∘ p ∘ A.chart x
def Holomorphic:=∀x,AnalyticAt ℂ (transition A B p x) (center A x)
abbrev coordinate:ℂ→ℂ:=fun z=>transition A B p x z-center B (p x)

theorem starts:transition A B p x (center A x)=center B (p x):=by
  change (B.chart _).symm (p (A.chart x (center A x)))=_
  rw [pivot]

theorem window:∀ᶠz in 𝓝 (center A x),p (A.chart x z)∈(B.chart (p x)).target:=by
  apply (p.continuous.continuousAt.comp ((A.chart x).continuousAt (middle A x))).preimage_mem_nhds
  rw [comp_apply,pivot]
  exact (B.chart (p x)).open_target.mem_nhds (B.center _)

variable {A B p x}(h:Holomorphic A B p)

include h in
theorem regular {a:Y→ℂ}(l:Regular B (p x) a):Regular A x (a ∘ p):=by
  change AnalyticAt ℂ (a ∘ B.chart (p x)) (center B (p x)) at l
  rw [←starts A B p x] at l
  refine (l.comp (h x)).congr ?_
  filter_upwards [window A B p x] with z hz
  exact congrArg a ((B.chart _).right_inv hz)

theorem across (t:Small B (p x)){y:X}(m:p y∈t.toDisk.U)(l:y∈(A.chart x).target)
    (a:AnalyticAt ℂ (transition A B p x) ((A.chart x).symm y))
    (s:∀ᶠz in 𝓝 ((A.chart x).symm y),p (A.chart x z)∈(B.chart (p x)).target):
    ∀ᶠz in 𝓝 ((A.chart x).symm y),HasDerivAt (branch B (p x) (p y) ∘p∘A.chart x)
      (deriv (coordinate A B p x) z/(coordinate A B p x z)) z:=by
  have j:transition A B p x ((A.chart x).symm y)=(B.chart (p x)).symm (p y):=
    congrArg ((B.chart (p x)).symm ∘ p) ((A.chart x).right_inv l)
  have b:=branch_derivative t m
  rw [←j] at b
  filter_upwards [a.eventually_analyticAt,a.continuousAt.eventually b,eventually_mem_nhds_iff.mpr s] with z q r k
  have c:branch B (p x) (p y) ∘p∘A.chart x=ᶠ[𝓝 z]
      (branch B (p x) (p y) ∘ B.chart (p x)) ∘ transition A B p x:=
    Filter.Eventually.mono k (fun _ e=>congrArg (branch B (p x) (p y)) ((B.chart _).right_inv e).symm)
  rw [coordinate,deriv_sub_const,div_eq_mul_inv,mul_comm]
  exact (r.comp z q.differentiableAt.hasDerivAt).congr_of_eventuallyEq c

end SharpPeriods.PureRamified
end

noncomputable section
open Set CategoryTheory Function Filter
open scoped Classical Topology
namespace SharpPeriods.PureRamified
open PureMeridian PureLogarithm PureCup PureDisk PureGerms PureMarks PurePole
variable {X Y:TopCat.{0}}(A:Atlas X)(B:Atlas Y)(p:C(X,Y))(x:X)

variable {A B p x}(h:Holomorphic A B p){n:ℕ}(hn:Order (coordinate A B p x) (center A x) n)

include h hn in
theorem adjust:∃a,Regular A x a ∧ ∀ᶠy in 𝓝 x,p y≠p x →
    Same y (branch B (p x) (p y) ∘ p) (a + (n:ℂ) • branch A x y):=by
  obtain ⟨u,hu,v⟩:=hn.derivative
  obtain ⟨a,j,w⟩:=primitives hu
  obtain ⟨t,_⟩:=small A x univ_mem
  obtain ⟨s,_⟩:=small B (p x) univ_mem
  have l:=((A.chart x).symm.continuousAt (A.center x)).eventually
    ((eventually_mem_nhds_iff.mpr (v.and w)).and
      ((h x).eventually_analyticAt.and (eventually_mem_nhds_iff.mpr (window A B p x))))
  refine ⟨a,j,?_⟩
  filter_upwards [l,t.c.open_target.mem_nhds t.mem,p.continuous.continuousAt.preimage_mem_nhds
    (s.c.open_target.mem_nhds s.mem),(A.chart x).open_target.mem_nhds (A.center x)] with y r ht hs b m
  have e:y≠x:=fun z=>m (congrArg p z)
  have a':y∈t.toDisk.U:=by rw [t.set_U];exact ⟨ht,e⟩
  have bs:p y∈s.toDisk.U:=by rw [s.set_U];exact ⟨hs,m⟩
  have d:(A.chart x).symm y≠center A x:=by
    intro k;exact e (((A.chart x).right_inv b).symm.trans ((congrArg (A.chart x) k).trans (pivot _ _)))
  apply PurePositive.local_constant (f:=branch B (p x) (p y) ∘ p - (a+(n:ℂ) • branch A x y)) b
  filter_upwards [r.1,branch_derivative t a',across s bs b r.2.1 r.2.2,eventually_ne_nhds d] with z e' i d' u'
  have q:=d'.sub (e'.2.add (i.const_mul (n:ℂ)))
  have f:HasDerivAt ((branch B (p x) (p y) ∘ p - (a+(n:ℂ) • branch A x y)) ∘ A.chart x) 0 z:=by
    rw [(e'.1 u').2,div_eq_mul_inv,sub_self] at q
    exact q
  exact ⟨f.differentiableAt,f.deriv⟩

end SharpPeriods.PureRamified
end

noncomputable section
open Set CategoryTheory Function Filter
open scoped Classical Topology
namespace SharpPeriods.PureRamified
open PureMeridian PureLogarithm PureCup PureDisk PureGerms PureMarks PurePole
variable {X Y:TopCat.{0}}(A:Atlas X)(B:Atlas Y)(p:C(X,Y))(x:X)

variable {A B p x} (h:Holomorphic A B p){M:Finset X}{N:Finset Y}(m:MapsTo p (W M) (W N))

include h m in
theorem exists_order [T1Space X](u:p x∈N):∃n,0<n ∧ Order (coordinate A B p x) (center A x) n:=by
  have v:AnalyticAt ℂ (coordinate A B p x) (center A x):=(h x).sub analyticAt_const
  have t: W (M.erase x)∈𝓝 (A.chart x (center A x)):=by rw [pivot];exact (opens _).mem_nhds (by simp [W])
  have w:∀ᶠz in 𝓝 (center A x),z≠center A x → coordinate A B p x z≠0:=by
    filter_upwards [window A B p x,(A.chart x).open_source.mem_nhds (middle _ _),
      ((A.chart x).continuousAt (middle A x)).preimage_mem_nhds t] with z a b k e s
    have l:A.chart x z ≠x:=fun o=>e (((A.chart x).left_inv b).symm.trans (congrArg (A.chart x).symm o))
    have d:p (A.chart x z)∈W N:=m (fun g=>k (Finset.mem_erase.mpr ⟨l,g⟩))
    have i:=congrArg (B.chart (p x)) (sub_eq_zero.mp s)
    change B.chart (p x) ((B.chart (p x)).symm (p (A.chart x z)))=B.chart (p x) (center B (p x)) at i
    rw [(B.chart _).right_inv a,pivot] at i
    exact d (i.symm ▸ u)
  obtain ⟨n,k⟩:=order v (fun s=>by
    have q:∀ᶠz in 𝓝[≠] (center A x),coordinate A B p x z≠0:=eventually_nhdsWithin_iff.mpr w
    obtain ⟨z,e,i⟩:=(q.and (s.filter_mono nhdsWithin_le_nhds)).exists
    exact e i)
  exact ⟨n,k.pos (by rw [coordinate,starts,sub_self]),k⟩

end SharpPeriods.PureRamified
