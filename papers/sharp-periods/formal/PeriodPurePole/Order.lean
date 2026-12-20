module

public import PeriodPureLogarithm

@[expose] public section

/-! # Local order of a holomorphic function -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm
variable {f g:ℂ→ℂ}{z:ℂ}

def Order (f:ℂ→ℂ)(z:ℂ)(n:ℕ):=∃a,AnalyticAt ℂ a z ∧ a z≠0 ∧ f=ᶠ[𝓝 z]fun w=>(w-z)^n*a w

theorem order (h:AnalyticAt ℂ f z)(t:¬f=ᶠ[𝓝 z]0):∃n,Order f z n:=
  h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr t

theorem Order.pos {n:ℕ}(v:Order f z n)(e:f z=0):0<n:=by
  obtain ⟨a,_,u,w⟩:=v
  by_contra! p
  have t:=w.eq_of_nhds
  rw [e,Nat.eq_zero_of_le_zero p,pow_zero,one_mul] at t
  exact u t.symm

theorem slope (h:AnalyticAt ℂ f z):∃a,AnalyticAt ℂ a z ∧ ∀ᶠw in 𝓝 z,f w=f z+(w-z)*a w:=by
  let k:=fun w=>f w-f z
  have l:AnalyticAt ℂ k z:=h.sub analyticAt_const
  by_cases t:k=ᶠ[𝓝 z]0
  · refine ⟨fun _=>0,analyticAt_const,?_⟩
    filter_upwards [t] with w e
    rw [mul_zero,add_zero]
    exact sub_eq_zero.mp e
  obtain ⟨n,v⟩:=order l t
  have u:=v.pos (sub_self _)
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero u.ne'
  obtain ⟨g,p,_,q⟩:=v
  refine ⟨fun w=>(w-z)^m*g w,((analyticAt_id.sub analyticAt_const).pow m).mul p,?_⟩
  filter_upwards [q] with y hy
  rw [←mul_assoc,←pow_succ']
  exact sub_eq_iff_eq_add'.mp hy

theorem Order.one (h:AnalyticAt ℂ f z)(e:f z=0)(p:deriv f z≠0):Order f z 1:=by
  obtain ⟨a,k,v⟩:=slope h
  have t:f=ᶠ[𝓝 z] fun w=>(w-z)*a w:=by rw [e] at v;exact v.mono (fun _ t=>t.trans (zero_add _))
  have d:=(((hasDerivAt_id z).sub_const z).mul k.differentiableAt.hasDerivAt).congr_of_eventuallyEq t
  have m:deriv f z=a z:=by simpa using d.deriv
  exact ⟨a,k,m ▸ p,by simpa only [pow_one] using t⟩

end SharpPeriods.PurePole
