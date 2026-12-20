module

public import PeriodPureGerms.Subdivision

@[expose] public section

/-! # Local comparison of primitives of singular cocycles -/

noncomputable section
open Set CategoryTheory Filter
open scoped Classical Topology
namespace SharpPeriods.PureGerms
open Cycles.Chains Cycles.Transport PureCup PureDisk PureLocal
variable {X Y:TopCat.{0}} {I:Type} {U:Set X} {f g:Raw X 1} {a b:X→ℂ}

def Near (f:Raw X 1) (x:X) (a:X→ℂ):=∃U∈𝓝 x,Pulls f a U

def Equal (f g:Raw X 1) (x:X):=∃U∈𝓝 x,∀σ∈within U 1,f σ=g σ

theorem stable_all (h:diff f=0) (c:Chain X 1) (k:ℕ):extend f (repeated X 1 k c)=extend f c:=by
  let C:Cover X Unit:=⟨fun _=>univ,fun _=>isOpen_univ,fun _=>⟨(),mem_univ _⟩⟩
  exact stable C (fun _ _=>by rw [h];rfl) (fun _ _=>Or.inl ⟨(),fun _=>mem_univ _⟩) k

theorem coincide (h:diff f=0) (t:diff g=0) (v:∀x,Equal f g x) :f=g:=by
  choose U u e using v
  let B:Cover X X:=⟨fun i=>interior (U i),fun _=>isOpen_interior,fun x=>⟨x,mem_interior_iff_mem_nhds.mpr (u x)⟩⟩
  funext σ
  obtain ⟨k,hk⟩:=(B.small_atom σ).exists
  rw [←extend_atom f,←extend_atom g,←stable_all h (atom σ) k,←stable_all t (atom σ) k]
  refine supported_ext ?_ hk
  intro τ a
  obtain ⟨i,hi⟩:=inside B a
  rw [extend_atom,extend_atom,e i _ (fun z=>interior_subset (hi z))]

theorem Near.agree {x:X}(h:Near f x a) (t:Near g x a):Equal f g x:=by
  obtain ⟨U,u,p⟩:=h
  obtain ⟨W,w,q⟩:=t
  exact ⟨_,inter_mem u w,fun σ k=>(p σ fun j=>(k j).1).trans (q σ fun j=>(k j).2).symm⟩

theorem Near.continue {x:X}(h:Near f x a):∀ᶠy in 𝓝 x,Near f y a:=by
  obtain ⟨U,u,p⟩:=h
  exact (eventually_mem_nhds_iff.mpr u).mono fun _ k=>⟨_,k,p⟩

def Same (x:X) (a b:X→ℂ):=∀ᶠz in 𝓝 x,a z-b z=a x-b x

theorem Same.symm {x:X}(h:Same x a b):Same x b a:=h.mono fun _ e=>by linear_combination -e

theorem Same.trans {x:X}{c:X→ℂ}(h:Same x a b)(k:Same x b c):Same x a c:=
  (h.and k).mono fun _ ⟨e,t⟩=>by linear_combination e+t

theorem Near.change {x:X}(h:Near f x a)(k:Same x a b):Near f x b:=by
  obtain ⟨U,u,p⟩:=h
  refine ⟨_,inter_mem u k,fun σ s=>?_⟩
  rw [p σ (fun j=>(s j).1)]
  exact sub_eq_sub_iff_sub_eq_sub.mpr ((s (.single 1)).2.trans (s (.single 0)).2.symm)

theorem Near.same {x:X}(h:Near f x a)(k:Near f x b)(hp:PurePotential.BasisAt x):Same x a b:=by
  obtain ⟨U,u,p⟩:=h
  obtain ⟨W,w,q⟩:=k
  filter_upwards [reaches (inter_mem u w) hp] with y hy
  obtain ⟨σ,s,t,v⟩:=hy
  have e:delta a σ=delta b σ:=(p σ fun j=>(s j).1).symm.trans (q σ fun j=>(s j).2)
  rw [delta,delta,t,v] at e
  exact sub_eq_sub_iff_sub_eq_sub.mp e

end SharpPeriods.PureGerms
