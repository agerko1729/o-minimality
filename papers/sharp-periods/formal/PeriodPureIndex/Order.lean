module

public import PeriodPureIndex.Log

@[expose] public section

/-! # The meridian period of a coordinate power -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

def Has (A:Atlas X)(a:X→ℂ)(x:X)(n:ℤ):=∃g:X→ℂ,
  ∀ᶠy in 𝓝 x,Unit g y ∧ (y≠x→a y=coord A x y ^ n*g y)

theorem continuous_coord (k:y∈(A.chart x).target):ContinuousAt (coord A x) y:=
  ((A.chart x).symm.continuousAt k).sub continuousAt_const

theorem coord_ne (k:y∈(A.chart x).target)(t:y≠x):coord A x y≠0:=
  sub_ne_zero.mpr fun e=>t ((A.chart x).symm.injOn k (A.center x) e)

theorem direction (d:Small A x)(hy:y∈d.toDisk.U):
    Lift (coord A x) y (fun z=>d.toDisk.germ y z-log (dir (d.toDisk.choose y))):=by
  let D:=d.toDisk
  let b:=D.choose y
  have t:y∈(D.side b).target:=D.chosen hy
  have e:dir b*D.v y∈slitPlane:=t.2
  have b':dir b≠0:=left_ne_zero_of_mul (slitPlane_ne_zero e)
  have g:ContinuousAt D.v y:=(d.c.symm.continuousAt hy.1).sub continuousAt_const
  refine ⟨((g.const_mul _).clog e).sub continuousAt_const,?_⟩
  filter_upwards [(D.side b).open_target.mem_nhds t] with z s
  change exp (log (dir b*D.v z)-log (dir b))=_
  rw [exp_sub,exp_log (slitPlane_ne_zero (show dir b*D.v z∈slitPlane from s.2)),exp_log b',mul_div_cancel_left₀ _ b']
  exact congrFun (PureLogarithm.value d) z

theorem detect [T1Space X](S:System A M){u:H M}(h:ReadsIn M f u)(k:Integrates M a f)
    (x:M){n:ℤ}(p:Has A a x n):S.periods u x=(n:ℂ)*unitPeriod:=by
  obtain ⟨g,b⟩:=p
  have t:=localLift (b.mono fun _ hy=>hy.1)
  let l:=liftLog g x
  obtain ⟨d,m⟩:=small A x (inter_mem ((S.c x).open_target.mem_nhds (S.patch x).mem)
    (inter_mem t (eventually_mem_nhds_iff.mpr b)))
  have q:d.toDisk.full⊆(S.d x).full:=fun _ b=>(m b).1
  have w:d.toDisk.U⊆W M:=(d.restrict (S.patch x) q).trans (S.punctures x)
  have c:=closed_iff.mpr h.closed
  rw [S.eval h,←d.nested (S.patch x) q (c.mono (S.punctures x))]
  apply d.toDisk.detect (c.mono w) (a:=l)
  intro y hy
  have ny:y≠x:=fun e=>w hy (e.symm ▸ x.prop)
  let j:=fun z=>d.toDisk.germ y z-log (dir (d.toDisk.choose y))
  have dj:Lift (coord A x) y j:=direction d hy
  have dl:Lift g y l:=(m hy.1).2.1
  have dl':Lift a y (l+(n:ℂ) • j):=by
    refine ⟨dl.1.add (dj.1.const_mul _),?_⟩
    filter_upwards [dl.2,dj.2,(m hy.1).2.2,eventually_ne_nhds ny] with z e r v t
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,exp_add,exp_int_mul,e,r,v.2 t,mul_comm]
  refine (k _ (w hy) _ dl').change (Filter.Eventually.of_forall fun z=>?_ )
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,j]
  ring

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

theorem Unit.mul (u:Unit a x)(v:Unit b x):Unit (a*b) x:=⟨u.1.mul v.1,mul_ne_zero u.2 v.2⟩
theorem Unit.pow (u:Unit a x)(n:ℤ):Unit (a^n) x:=⟨u.1.zpow₀ n (Or.inl u.2),zpow_ne_zero _ u.2⟩
theorem Unit.congr (u:Unit a x)(e:b=ᶠ[𝓝 x]a):Unit b x:=⟨u.1.congr_of_eventuallyEq e,e.eq_of_nhds.symm ▸ u.2⟩
theorem Has.mul (h:Has A a x l)(k:Has A b x n):Has A (a*b) x (l+n):=by
  obtain ⟨c,h⟩:=h;obtain ⟨d,k⟩:=k
  refine ⟨c*d,?_⟩
  filter_upwards [h,k,(A.chart x).open_target.mem_nhds (A.center x)] with y r t e
  refine ⟨r.1.mul t.1,fun s=>?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,r.2 s,t.2 s,zpow_add₀ (coord_ne e s),mul_mul_mul_comm]

theorem Has.pow (h:Has A a x l)(n:ℤ):Has A (a^n) x (l*n):=by
  obtain ⟨c,h⟩:=h
  refine ⟨c^n,?_⟩
  filter_upwards [h] with y r
  refine ⟨r.1.pow n,fun s=>?_⟩
  change a y ^ n=_ * c y ^ n
  rw [r.2 s,mul_zpow,zpow_mul]

theorem Has.zero (e:∀ᶠy in 𝓝 x,Unit a y):Has A a x 0:=
  ⟨a,e.mono fun _ v=>⟨v,fun _=>by rw [zpow_zero,one_mul]⟩⟩

def Achieves (A:Atlas X)(p:X→ℤ):=∃a:X→ℂ,∀x,Has A a x (p x)
theorem achieves (A:Atlas X):Achieves A 0:=⟨1,fun _=>Has.zero (.of_forall fun _=>⟨continuousAt_const,one_ne_zero⟩)⟩
theorem Achieves.add (h:Achieves A p)(k:Achieves A q):Achieves A (p+q):=by
  obtain ⟨a,u⟩:=h;obtain ⟨b,v⟩:=k
  exact ⟨a*b,fun x=>(u x).mul (v x)⟩
theorem Achieves.scale (h:Achieves A p)(n:ℤ):Achieves A (n • p):=by
  obtain ⟨a,u⟩:=h
  exact ⟨a^n,fun x=>by change Has A _ x (n*p x);rw [mul_comm];exact (u x).pow n⟩

theorem deleted (A:Atlas X)(h:ContinuousAt a x)(k:ContinuousAt b x)
    (e:∀ᶠy in 𝓝 x,y≠x→a y=b y):a x=b x:=by
  let w:=(A.chart x).symm x
  have s:w∈(A.chart x).source:=PureLogarithm.middle A x
  have t:Tendsto (A.chart x) (𝓝 w) (𝓝 x):=by
    have t:=(A.chart x).continuousAt s
    rwa [ContinuousAt,(A.chart x).right_inv (A.center x)] at t
  have u:a ∘ A.chart x=ᶠ[𝓝[≠] w] b ∘ A.chart x:=by
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [t.eventually e,(A.chart x).open_source.mem_nhds s] with z a' b' n
    exact a' fun i=>n (((A.chart x).left_inv b').symm.trans (congrArg (A.chart x).symm i))
  exact tendsto_nhds_unique ((h.tendsto.comp t).mono_left nhdsWithin_le_nhds)
    (((k.tendsto.comp t).mono_left nhdsWithin_le_nhds).congr' u.symm)

end SharpPeriods.PureIndex
