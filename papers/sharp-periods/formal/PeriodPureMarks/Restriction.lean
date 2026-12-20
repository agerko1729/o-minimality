module

public import PeriodPureMarks.System

@[expose] public section

/-! # Injectivity of restriction across punctures -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMarks
open PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}

namespace System
variable {M:Finset X}(S:System A M)

theorem ordinary (x:X)(k:ClosedIn (S.d x).full f):∃a:X→ℂ,Pulls f a (S.d x).full:=by
  apply PureDisk.primitive _ (S.d x).src k
  rw [(S.d x).source];exact convex_ball ..

theorem vanishing (u:V X 1):S.periods (res M u)=0:=by
  obtain ⟨f,h⟩:=exists_rep u
  funext x
  rw [S.eval (PureGerms.read (i _) h)]
  obtain ⟨a,l⟩:=S.ordinary x (ClosedIn.global h.closed _)
  exact (S.d x).trivial (a:=a) fun σ k=>l _ fun j=>(k j).1

include S in
theorem injection :Injective (res M):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  obtain ⟨f,hf⟩:=exists_rep u
  obtain ⟨a,ha⟩:=(PureGerms.boundary (PureGerms.read (i (W M)) hf)).mp h
  let b:X→ℂ:=fun x=>if k:x∈W M then a ⟨x,k⟩ else 0
  have t:Pulls f b (W M):=by
    intro σ k
    have e:=congrFun ha (lift σ k)
    change f σ=a ⟨_,k (.single 1)⟩-a ⟨_,k (.single 0)⟩ at e
    simpa only [delta,b,atV,dite_eq_left (k (.single 1)),dite_eq_left (k (.single 0))] using e
  choose p hp using fun x:X=>S.ordinary x (ClosedIn.global hf.closed _)
  let q (x:X):=(S.d x).anchor true
  let l:=fun x:X=>b (q x)-p x (q x)
  have r (x y:X)(hy:y∈(S.d x).U):b y-p x y=l x:=
    constant (S.d x).joined (S.punctures x) (fun _ v=>v.1) t (hp x) hy ((S.d x).mem true ((S.d x).here _ _))
  let c:=fun x=>if x∈M then p x x+l x else b x
  have s (x:X):Near f x c:=by
    have hx:= (S.patch x).mem
    by_cases j:x∈M
    · have w (y:X)(hy:y∈(S.d x).full):c y=p x y+l x:=by
        by_cases v:y∈M
        · rw [S.unique v (subset_closure hy)]
          exact ite_eq_left j
        have a':y∈(S.d x).U:=by
          rw [(S.patch x).set_U];exact ⟨hy,fun e=>v (mem_singleton_iff.mp e ▸ j)⟩
        exact (ite_eq_right v).trans (sub_eq_iff_eq_add'.mp (r x y a'))
      apply Near.change ⟨_,(S.c x).open_target.mem_nhds hx,hp x⟩
      filter_upwards [(S.c x).open_target.mem_nhds hx] with y hy
      rw [w y hy,w x hx];ring
    have k:=S.outside j
    have t':Near f x b:=⟨_,(S.c x).open_target.mem_nhds hx,fun σ d=>t σ fun j=>k (d j)⟩
    apply t'.vary
    filter_upwards [(S.c x).open_target.mem_nhds hx] with y hy
    exact (ite_eq_right (k hy)).symm
  apply (PureGerms.boundary hf).mpr
  exact ⟨c,coincide hf.closed (coboundary c).closed fun x=>(s x).agree (Near.global c x)⟩

end System
end SharpPeriods.PureMarks
