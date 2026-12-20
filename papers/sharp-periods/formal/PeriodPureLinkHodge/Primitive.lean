module

public import PeriodPureLink

@[expose] public section

/-! # Local primitives of the product of holomorphic and logarithmic data -/

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkHodge
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

open PureLogarithm (Regular density Integrates LogForm center pivot middle)
variable {p q c l s:X→ℂ}

theorem normalize (h:Has A f)(x:X):∃p,Regular A x p ∧ p x=0 ∧ Near f x p:=by
  obtain ⟨p,k,j⟩:=h x
  exact ⟨fun y=>p y-p x,k.sub analyticAt_const,sub_self _,Near.change j (.of_forall fun _=>by ring)⟩

theorem removable (k:Regular A x p)(t:p x=0)(h:LogForm A M b c):
    ∃u:ℂ→ℂ,AnalyticAt ℂ u (center A x)∧∀ᶠz in 𝓝 (center A x),
      A.chart x z∈W M→density A (p*b) x z=u z:=by
  obtain ⟨l,hl,n⟩:=PurePole.slope k
  obtain ⟨g,hg,m⟩:=h.2 x
  have e:(p ∘ A.chart x) (center A x)=0:=by rw [Function.comp_apply,pivot,t]
  refine ⟨fun z=>p (A.chart x z)*g z+l z*c x,(k.mul hg).add (hl.mul analyticAt_const),?_⟩
  filter_upwards [n,m] with z r s w
  change p (A.chart x z)=(p ∘ A.chart x) (center A x)+(z-center A x)*l z at r
  rw [e,zero_add] at r
  rw [show density A (p*b) x z=p (A.chart x z)*density A b x z from mul_assoc ..,s w]
  by_cases j:z=center A x
  · rw [j,pivot] at w;rw [h.1 x w,zero_mul,add_zero,mul_zero,add_zero]
  rw [r]
  field_simp

theorem primitive [T1Space X](k:Regular A x p)(t:p x=0)(h:LogForm A M b c):
    ∃l,∀ᶠy in 𝓝 x,y∈W M→Integrates A (p*b) y l:=by
  obtain ⟨a,j,e⟩:=removable k t h
  obtain ⟨l,_,u⟩:=PureLogarithm.primitives j
  have v:∀ᶠz in 𝓝 (center A x),A.chart x z∈W M→Integrates A (p*b) (A.chart x z) l:=by
    filter_upwards [eventually_mem_nhds_iff.mpr e,eventually_mem_nhds_iff.mpr u,
      (A.chart x).open_source.mem_nhds (middle _ _)] with z r s d w
    apply PureLogarithm.from_chart d
    filter_upwards [r,s,((A.chart x).continuousAt d).eventually ((PureMarks.opens M).mem_nhds w)] with y ry sy wy
    rwa [ry wy]
  refine ⟨l,?_⟩
  filter_upwards [(A.chart x).open_target.mem_nhds (A.center x),
    ((A.chart x).symm.continuousAt (A.center x)).eventually v] with y g w
  rwa [(A.chart x).right_inv g] at w

end SharpPeriods.PureLinkHodge
end

noncomputable section
open Filter Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureLinkHodge
open PureLink
open Cycles.Chains Cycles.Transport PureGerms PureDisk PureCup
open PureHigher (In EqIn)
open RelativeBetti (lattice)
variable {X Y:TopCat.{0}} {n:ℕ} {D:Set X} {x:X} {a b:X→ℂ}

variable {f g:Raw X 1}{u u':Rel D}{v v':Open D}

variable {f' g':Raw X 1} {t t':V X 2}
local notation "B" => PureCup.prod

open PureMeridian (IntVal)
open PureMarks (System)
variable {A:Atlas X} {M:Finset X}(S:System A M)

open PureMarks (W Space ReadsIn)

open PureLogarithm (Regular density Integrates LogForm center pivot middle)
variable {p q c l s:X→ℂ}

theorem transition (k:Same x p q)(hl:Integrates A (p*b) x l)(hs:Integrates A (q*b) x s)(hc:Integrates A b x c):
    Same x (l-s) ((p x-q x) • c):=by
  refine PureLogarithm.constant (A:=A) ?_
  filter_upwards [k,hl,hs,hc] with y e i j w
  refine ⟨i.1.sub j.1,analyticAt_const.mul w.1,?_⟩
  have t:PureLogarithm.D A y (l-s)=PureLogarithm.D A y l-PureLogarithm.D A y s:=
    (i.1.differentiableAt.hasDerivAt.sub j.1.differentiableAt.hasDerivAt).deriv
  have r:PureLogarithm.D A y ((p x-q x) • c)=(p x-q x)*PureLogarithm.D A y c:=
    (w.1.differentiableAt.hasDerivAt.const_mul _).deriv
  rw [t,r,i.2,j.2,w.2,Pi.mul_apply,Pi.mul_apply,←sub_mul,e]

def edge (g:Raw X 1)(a p l:X→ℂ):=base (p-a) g-delta l

theorem agrees (ag:PureLogarithm.Integral A M b g)(z:x∈W M)
    (hp:Near f x p)(hq:Near f x q)(hl:Integrates A (p*b) x l)(hs:Integrates A (q*b) x s):
    At x (edge g a p l) (edge g a q s):=by
  obtain ⟨c,⟨U,u,t⟩,w⟩:=ag x z
  have e:=hp.same hq (paths (A.chart x) (A.center x))
  have r:=transition e hl hs w
  refine ⟨_,inter_mem u (inter_mem e r),fun σ k=>?_⟩
  have v:p (atV σ 0)-q (atV σ 0)=p x-q x:=(k (.single 0)).2.1
  have j (i):l (atV σ i)-s (atV σ i)-(p x-q x)*c (atV σ i)=l x-s x-(p x-q x)*c x:=(k (.single i)).2.2
  simp only [edge,base,Pi.sub_apply,t σ (fun i=>(k i).1),delta]
  linear_combination (c (atV σ 1)-c (atV σ 0))*v - j 1 + j 0

theorem differential [T1Space X](hg:In (W M) g)(hp:Near f x p)(k:x∈M→p=ᶠ[𝓝 x]a):
    At x (diff (edge g a p l)) (B (f-delta a) g):=by
  have m:Near (f-delta a) x (p-a):=hp.sub (Near.global a x)
  rw [edge,PureHigher.sub,(coboundary l).closed,sub_zero]
  by_cases t:x∈M
  · have n:∀ᶠy in 𝓝 x,(p-a) y=0:=(k t).mono fun _ e=>sub_eq_zero.mpr e
    have v:At x (f-delta a) 0:=by
      obtain ⟨U,u,r⟩:=m.vary (show p-a=ᶠ[𝓝 x] 0 from n)
      exact ⟨U,u,fun σ j=>(r σ j).trans (sub_self _)⟩
    exact (base_zero n).closed.trans (v.product g).symm
  have v:At x (diff (base (p-a) g)) (B (delta (p-a)) g):=⟨_,(PureMarks.opens M).mem_nhds t,baseIn hg⟩
  exact v.trans ((At.symm m).mul (At.whole rfl))

end SharpPeriods.PureLinkHodge
