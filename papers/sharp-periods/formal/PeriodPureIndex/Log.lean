module

public import PeriodPureOpen

@[expose] public section

/-! # Integral singular periods from a continuous logarithm -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


def Unit (a:X→ℂ)(x:X):=ContinuousAt a x ∧ a x≠0
def Lift (a:X→ℂ)(x:X)(b:X→ℂ):=ContinuousAt b x ∧ ∀ᶠz in 𝓝 x,exp (b z)=a z
def liftLog (a:X→ℂ)(x y:X):=log (a y/a x)+log (a x)

theorem Lift.same {g:X→ℂ}(h:Lift a x b)(k:Lift a x g):Same x b g:=by
  let d:=fun y:X=>(b y-g y)-(b x-g x)
  have m:ContinuousAt (fun y=>(d y).im) x:=continuous_im.continuousAt.comp ((h.1.sub k.1).sub continuousAt_const)
  have o:d x=0:=sub_self _
  have s:∀ᶠy in 𝓝 x,(d y).im∈Ioo (-Real.pi) Real.pi:=by
    apply m.eventually
    change Ioo (-Real.pi) Real.pi ∈𝓝 (d x).im
    rw [o,zero_im]
    exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
  filter_upwards [s,h.2,k.2] with y t j l
  have q:exp (d y)=1:=by
    rw [show d y=b y-g y-(b x-g x) from rfl,exp_sub,exp_sub,exp_sub,
      j.trans l.symm,h.2.self_of_nhds.trans k.2.self_of_nhds.symm,div_self (exp_ne_zero _),div_self (exp_ne_zero _),div_one]
  exact sub_eq_zero.mp ((log_exp t.1 t.2.le).symm.trans (by rw [q,log_one]))

theorem localLift (k:∀ᶠy in 𝓝 x, Unit a y):∀ᶠy in 𝓝 x,Lift a y (liftLog a x):=by
  have u:=k.self_of_nhds
  have t:∀ᶠy in 𝓝 x,a y/a x∈slitPlane:=by
    refine (u.1.div_const _).eventually (isOpen_slitPlane.mem_nhds ?_)
    change a x/a x∈slitPlane
    rw [div_self u.2];exact one_mem_slitPlane
  filter_upwards [t,k] with y i j
  refine ⟨((j.1.div_const _).clog i).add continuousAt_const,?_⟩
  filter_upwards [j.1.eventually_ne j.2] with z l
  rw [liftLog,exp_add,exp_log (div_ne_zero l u.2),exp_log u.2,div_mul_cancel₀ _ u.2]

def Integrates (M:Finset X)(a:X→ℂ)(f:Raw X 1):=∀x∈W M,∀b,Lift a x b→Near f x b

theorem integrate [T1Space X](k:∀x∈W M,Unit a x):
    ∃f:Raw X 1,ClosedIn (W M) f∧Integrates M a f:=by
  have t (x:X)(hx:x∈W M):∀ᶠy in 𝓝 x,Lift a y (liftLog a x):=
    localLift (Filter.mem_of_superset ((opens M).mem_nhds hx) fun y hy=>k y hy)
  have v (x:X)(hx:x∈W M):= (t x hx).self_of_nhds
  obtain ⟨f,b,c⟩:=glueIn (opens M) (liftLog a) fun x hx=>by
    filter_upwards [t x hx,(opens M).mem_nhds hx] with y l hy
    exact l.same (v y hy)
  exact ⟨f,b,fun x hx _ r=>(c x hx).change ((v x hx).same r)⟩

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

theorem turns {a b:ℂ}(t:exp a=b):IntVal (unitPeriod⁻¹*(a-log b)):=by
  have p:exp a=exp (log b):=t.trans (exp_log (t ▸ exp_ne_zero a)).symm
  obtain ⟨k,hk⟩:=exp_eq_exp_iff_exists_int.mp p
  have k':a-log b=unitPeriod*(k:ℂ):=by
    simp only [unitPeriod];linear_combination hk
  exact ⟨k,by rw [k',inv_mul_cancel_left₀ unitPeriod_ne_zero]⟩

theorem normalized [T1Space X]{u:H M}(h:ReadsIn M f u)(t:∀x∈W M,Unit a x)(v:Integrates M a f):
    unitPeriod⁻¹ • u∈lattice (P (Space M)) 1:=by
  let p:=fun x:X=>log (a x)
  let g:=unitPeriod⁻¹ • (raw (W M) f - delta (p ∘ i (W M)))
  have k:Reads g (unitPeriod⁻¹ • u):=by
    simpa only [sub_zero] using (h.sub (coboundary _)).smul unitPeriod⁻¹
  refine (lattice_iff _).mpr ⟨_,k,integral_of_local k.closed fun y=>?_⟩
  have b:Lift a y (liftLog a y):=(localLift (Filter.mem_of_superset ((opens M).mem_nhds y.prop) fun r j=>t r j)).self_of_nhds
  obtain ⟨U,c,d⟩:=v y y.prop _ b
  have e:(i (W M)) ⁻¹' (U∩{z |exp (liftLog a y z)=a z})∈𝓝 y:=
    (i _).continuous.continuousAt.preimage_mem_nhds (inter_mem c b.2)
  refine ⟨_,e,fun σ j=>?_⟩
  let τ:=(i (W M)).comp σ
  have l (i):IntVal (unitPeriod⁻¹*(liftLog a y (atV τ i)-p (atV τ i))):=turns (j (.single i)).2
  change IntVal (unitPeriod⁻¹*(f τ-delta p τ))
  rw [d τ (fun z=>(j z).1)]
  convert (l 1).sub (l 0) using 1
  unfold delta;ring

end SharpPeriods.PureIndex
