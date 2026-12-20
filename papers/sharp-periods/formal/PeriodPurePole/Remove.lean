module

public import PeriodPurePole.Density

@[expose] public section

/-! # Continuation across removable poles -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {B:Atlas X}(h:PureLogarithm.Compatible A B) (k:PureLogarithm.Compatible B A)

variable {b v:X→ℂ}(j':Weak A b v)(t:∀y∈W M,v y=0)

include j' t in
theorem remove :∃a,LogForm A M a v ∧ ∀y∈W M,AnalyticAt ℂ (density A b y) (center A y)→a y=b y:=by
  choose g u p using j'
  let a:=fun y=>g y (center A y)/jac A y (center A y)
  have e (y:X):density A a y (center A y)=g y (center A y):=by
    rw [density,pivot];exact div_mul_cancel₀ _ (jac_ne (middle _ _))
  have k (y:X)(m:y∈W M)(l:AnalyticAt ℂ (density A b y) (center A y)):a y=b y:=by
    have q:=analytic_agreement l (u y)
      ((p y).mono fun z hz j=>by rw [hz j,t y m,zero_div,add_zero])
    rw [density,pivot] at q
    exact (div_eq_iff (jac_ne (middle A y))).mpr q.symm
  refine ⟨a,⟨t,fun x=>⟨g x,u x,?_⟩⟩,k⟩
  filter_upwards [p x,eventually_mem_nhds_iff.mpr (p x),(u x).eventually_analyticAt,
    (A.chart x).open_source.mem_nhds (middle A x)] with z j q r s w
  by_cases l:z=center A x
  · rw [l,e,sub_self,inv_zero,mul_zero,add_zero]
  have d:AnalyticAt ℂ (density A b x) z:=by
    have b':AnalyticAt ℂ (fun y=>g x y+v x/(y-center A x)) z:=
      r.add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr l))
    exact b'.congr ((Filter.Eventually.and q (eventually_ne_nhds l)).mono fun y h'=>(h'.1 h'.2).symm)
  change a (A.chart x z)*jac A x z=_
  rw [k _ w (regular A b s d)]
  exact (j l).trans (congrArg _ (div_eq_mul_inv _ _))

include j' t in
theorem weak [T1Space X](S:PureMarks.System A M):
    ∃u∈flag A M,∀x:M,S.periods u x=v x*Disk.unitPeriod:=by
  obtain ⟨_,p,_⟩:=remove j' t
  obtain ⟨u,j,_,s⟩:=simple S p
  exact ⟨u,j,s⟩

end SharpPeriods.PurePole
