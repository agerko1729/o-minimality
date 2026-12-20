module

public import PeriodPureIndex.Order

@[expose] public section

/-! # Removing intermediate zeros and comparing local coordinates -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

variable {l n:ℤ} {p q:X→ℤ}

variable [T1Space X](e:∀x∈W M,p x=0)

include e in
theorem restore (v:Achieves A p):∃a:X→ℂ,(∀x,Has A a x (p x)) ∧ ∀x∈W M,Unit a x:=by
  obtain ⟨b,k⟩:=v
  choose g t using k
  let a:=fun x=>g x x
  have m (x:X):∀ᶠy in 𝓝 x,y≠x→a y=coord A x y ^ (p x)*g x y:=by
    filter_upwards [eventually_mem_nhds_iff.mpr (t x),(opens (M.erase x)).mem_nhds (by simp [W]),
      (A.chart x).open_target.mem_nhds (A.center x)] with y j v' l n
    have w:y∈W M:=fun s=>v' (Finset.mem_erase.mpr ⟨n,s⟩)
    have a':ContinuousAt (fun z=> coord A x z^(p x)*g x z) y:=
      ((continuous_coord l).zpow₀ _ (Or.inl (coord_ne l n))).mul (mem_of_mem_nhds j).1.1
    apply deleted A (t y).self_of_nhds.1.1 a'
    filter_upwards [j,t y,eventually_ne_nhds n] with z b' c' d' s
    have i:=c'.2 s
    rw [e y w,zpow_zero,one_mul] at i
    exact i.symm.trans (b'.2 d')
  refine ⟨a,fun x=>⟨g x,((t x).mono fun _ h=>h.1).and (m x)⟩,fun x h=>?_⟩
  apply (t x).self_of_nhds.1.congr
  filter_upwards [m x] with y l
  by_cases n:y=x
  · subst y;rfl
  simpa only [e x h,zpow_zero,one_mul] using l n

include e in
theorem integral (v:Achieves A p)(S:System A M):
    ∃u∈lattice (P (Space M)) 1,∀x:M,S.periods u x=(p x:ℂ):=by
  obtain ⟨a,b,c⟩:=restore e v
  obtain ⟨f,t,j⟩:=integrate c
  obtain ⟨u,k⟩:=exists_class (closed_iff.mp t)
  refine ⟨unitPeriod⁻¹ • u,normalized k c j,fun x=>?_⟩
  rw [map_smul,Pi.smul_apply,smul_eq_mul,detect S k j x (b x),mul_comm (p x:ℂ),inv_mul_cancel_left₀ unitPeriod_ne_zero]

end SharpPeriods.PureIndex
end

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

variable {l n:ℤ} {p q:X→ℤ}

theorem translate (k:y∈(A.chart x).target):Has A (fun z=>coord A x z-coord A x y) y 1:=by
  let c:=A.chart x
  let p:=c.symm y
  have s:p∈c.source:=c.map_target k
  have t:c p=y:=c.right_inv k
  let b:=fun z=>coord A y (c z)
  have n:p∈domain c (A.chart y):=⟨s,by change c p∈(A.chart y).target;rw [t];exact A.center y⟩
  have a:AnalyticAt ℂ b p:=(A.compatible _ _ _ n).sub analyticAt_const
  have z:b p=0:=by rw [show b p=coord A y (c p) from rfl,t,coord,sub_self]
  have d:deriv b p≠0:=by
    have e:=PureLogarithm.jac_ne (A:=A) (x:=x) s
    change deriv (trans c (A.chart (c p))) p≠0 at e
    rw [t] at e
    change deriv (fun w=>trans c (A.chart y) w-(A.chart y).symm y) p≠0
    rwa [deriv_sub_const]
  obtain ⟨g,l,e,q⟩:=PurePole.Order.one a z d
  refine ⟨fun z=>(g (c.symm z))⁻¹,?_⟩
  have h:=c.symm.continuousAt k
  filter_upwards [c.open_target.mem_nhds k,h.eventually l.eventually_analyticAt,
    h.eventually (l.continuousAt.eventually_ne e),h.eventually q] with v i j m u
  refine ⟨⟨(j.continuousAt.comp (c.symm.continuousAt i)).inv₀ m,inv_ne_zero m⟩,fun _=>?_⟩
  change b (c.symm v)=(c.symm v-p)^1*g (c.symm v) at u
  rw [show b (c.symm v)=coord A y (c (c.symm v)) from rfl,c.right_inv i,pow_one] at u
  rw [zpow_one,u,mul_inv_cancel_right₀ m]
  exact sub_sub_sub_cancel_right _ _ _

theorem Has.congr (t:Has A a x n)(v:∀ᶠy in 𝓝 x,y≠x→b y=a y):Has A b x n:=by
  obtain ⟨g,l⟩:=t
  refine ⟨g,?_⟩
  filter_upwards [l,v] with y i j
  exact ⟨i.1,fun u=>(j u).trans (i.2 u)⟩

end SharpPeriods.PureIndex
